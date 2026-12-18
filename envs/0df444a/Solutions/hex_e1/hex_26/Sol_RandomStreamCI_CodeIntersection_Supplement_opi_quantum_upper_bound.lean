-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.Supplement.opi_quantum_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:15:51.580619+00:00
-- url     : https://prove2.me/submissions/4fb2c453-5bb5-4292-b7a1-a9f0acd10d58

import Definitions.hex_e7.hex_4e.Def_RandomStreamCI_CodeIntersection_Separation
import Definitions.hex_ff.hex_a8.Def_RandomStreamCI_CodeIntersection_Supplement_Asymptotics
import Definitions.hex_4d.hex_8e.Def_RandomStreamCI_CodeIntersection_Supplement_Quantum

open scoped BigOperators ComplexConjugate Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QUB


section fourier

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}

/-- The full `F_q`-bilinear pairing on unfolded words. -/
def dotW (y c : Fin n → Fin m → K) : K := ∑ i, ∑ j, y i j * c i j

lemma dotW_comm (y c : Fin n → Fin m → K) : dotW y c = dotW c y := by
  unfold dotW; simp [mul_comm]

lemma dotW_add_left (y y' c : Fin n → Fin m → K) : dotW (y + y') c = dotW y c + dotW y' c := by
  unfold dotW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [add_mul]

lemma dotW_add_right (y c c' : Fin n → Fin m → K) : dotW y (c + c') = dotW y c + dotW y c' := by
  rw [dotW_comm, dotW_add_left, dotW_comm c, dotW_comm c']

lemma dotW_neg_left (y c : Fin n → Fin m → K) : dotW (-y) c = -dotW y c := by
  unfold dotW; simp [Finset.sum_neg_distrib]

lemma dotW_neg_right (y c : Fin n → Fin m → K) : dotW y (-c) = -dotW y c := by
  rw [dotW_comm, dotW_neg_left, dotW_comm]

lemma dotW_sub_right (y c c' : Fin n → Fin m → K) : dotW y (c - c') = dotW y c - dotW y c' := by
  rw [sub_eq_add_neg, dotW_add_right, dotW_neg_right, ← sub_eq_add_neg]

lemma dotW_smul_left (a : K) (y c : Fin n → Fin m → K) : dotW (a • y) c = a * dotW y c := by
  unfold dotW; simp [Finset.mul_sum, mul_assoc]

lemma dotW_zero_left (c : Fin n → Fin m → K) : dotW 0 c = 0 := by unfold dotW; simp

lemma dotW_single (y : Fin n → Fin m → K) (i : Fin n) (j : Fin m) (v : K) :
    dotW y (Pi.single i (Pi.single j v)) = y i j * v := by
  unfold dotW
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · simp
  · intro i' _ hi'; simp [hi']
  · simp

variable (ψ : AddChar K ℂ)

/-- Additive characters of the word space. -/
def chiW (y c : Fin n → Fin m → K) : ℂ := ψ (dotW y c)

lemma chiW_add_left (y y' c : Fin n → Fin m → K) :
    chiW ψ (y + y') c = chiW ψ y c * chiW ψ y' c := by
  unfold chiW; rw [dotW_add_left, AddChar.map_add_eq_mul]

lemma chiW_add_right (y c c' : Fin n → Fin m → K) :
    chiW ψ y (c + c') = chiW ψ y c * chiW ψ y c' := by
  unfold chiW; rw [dotW_add_right, AddChar.map_add_eq_mul]

lemma chiW_comm (y c : Fin n → Fin m → K) : chiW ψ y c = chiW ψ c y := by
  unfold chiW; rw [dotW_comm]

lemma chiW_neg_right (y c : Fin n → Fin m → K) : chiW ψ y (-c) = conj (chiW ψ y c) := by
  unfold chiW; rw [dotW_neg_right, AddChar.map_neg_eq_conj]

lemma chiW_sub_right (y c c' : Fin n → Fin m → K) :
    chiW ψ y (c - c') = chiW ψ y c * conj (chiW ψ y c') := by
  rw [sub_eq_add_neg, chiW_add_right, chiW_neg_right]

lemma chiW_mul_conj (y c : Fin n → Fin m → K) : chiW ψ y c * conj (chiW ψ y c) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold chiW
  rw [AddChar.norm_apply]; simp

lemma chiW_zero_left (c : Fin n → Fin m → K) : chiW ψ 0 c = 1 := by
  unfold chiW; rw [dotW_zero_left, AddChar.map_zero_eq_one]

/-- Orthogonality of the characters. -/
lemma sum_chiW (hψ : ∃ a, ψ a ≠ 1) (y : Fin n → Fin m → K) :
    ∑ c, chiW ψ y c = if y = 0 then (Fintype.card (Fin n → Fin m → K) : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [chiW_zero_left]
  · obtain ⟨a, ha⟩ := hψ
    have hex : ∃ i j, y i j ≠ 0 := by
      by_contra h
      apply hy
      funext i j
      by_contra h'
      exact h ⟨i, j, h'⟩
    obtain ⟨i, j, hij⟩ := hex
    set c0 : Fin n → Fin m → K := Pi.single i (Pi.single j (a / y i j)) with hc0
    have hdot : dotW y c0 = a := by rw [hc0, dotW_single]; field_simp
    have hne : chiW ψ y c0 ≠ 1 := by unfold chiW; rw [hdot]; exact ha
    have hshift : ∑ c, chiW ψ y c = chiW ψ y c0 * ∑ c, chiW ψ y c := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft c0) _ _ (fun c => by
        simp only [Equiv.coe_addLeft]; rw [chiW_add_right])).symm
    have h1 : (1 - chiW ψ y c0) * ∑ c, chiW ψ y c = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

/-- Unitary Fourier transform and its inverse. -/
noncomputable def fourier (f : (Fin n → Fin m → K) → ℂ) (e : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ c, conj (chiW ψ e c) * f c

noncomputable def ifourier (g : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ e, chiW ψ e c * g e

/-- Squared ℓ² norm. -/
def nsq {α : Type*} [Fintype α] (f : α → ℂ) : ℝ := ∑ x, Complex.normSq (f x)

lemma nsq_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ nsq f :=
  Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)

lemma sqrt_card_sq : ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) *
    ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) =
      (Fintype.card (Fin n → Fin m → K) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

lemma card_ne_zero' : (Fintype.card (Fin n → Fin m → K) : ℂ) ≠ 0 := by
  have : 0 < Fintype.card (Fin n → Fin m → K) := Fintype.card_pos
  exact_mod_cast this.ne'

lemma ifourier_fourier (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (fourier ψ f) = f := by
  funext c
  unfold ifourier fourier
  set s : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) with hs
  have key : ∑ e, chiW ψ e c * (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) =
      s⁻¹ * ∑ u, f u * ∑ e, chiW ψ (c - u) e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [chiW_comm ψ (c - u) e, chiW_sub_right]
    ring
  rw [key]
  simp_rw [sum_chiW ψ hψ]
  rw [Finset.sum_eq_single c]
  · simp only [sub_self, if_true]
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, sqrt_card_sq]
    field_simp [card_ne_zero' (K := K) (n := n) (m := m)]
  · intro u _ hu
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hu)), mul_zero]
  · simp

lemma nsq_eq_re {α : Type*} [Fintype α] (f : α → ℂ) : nsq f = (∑ x, f x * conj (f x)).re := by
  unfold nsq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.mul_conj]; simp

lemma fourier_parseval_c (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    ∑ e, fourier ψ f e * conj (fourier ψ f e) = ∑ u, f u * conj (f u) := by
  unfold fourier
  set s : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) with hs
  have hsc : conj s = s := by rw [hs, Complex.conj_ofReal]
  have key : ∀ e, (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) * conj (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u)
      = s⁻¹ * s⁻¹ * ∑ u, ∑ u', f u * conj (f u') * chiW ψ (u' - u) e := by
    intro e
    rw [map_mul, map_inv₀, hsc, map_sum]
    rw [show (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) * (s⁻¹ * ∑ u, conj (conj (chiW ψ e u) * f u))
        = s⁻¹ * s⁻¹ * ((∑ u, conj (chiW ψ e u) * f u) * (∑ u, conj (conj (chiW ψ e u) * f u)))
        by ring]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [map_mul, Complex.conj_conj, chiW_comm ψ (u' - u) e, chiW_sub_right]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ u, ∑ e, ∑ u', f u * conj (f u') * chiW ψ (u' - u) e =
      f u * conj (f u) * (Fintype.card (Fin n → Fin m → K) : ℂ) := by
    intro u
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chiW ψ hψ]
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; rw [if_neg (sub_ne_zero.mpr hu'), mul_zero]
    · simp
  simp_rw [inner]
  rw [← Finset.sum_mul]
  have hss : s⁻¹ * s⁻¹ * (Fintype.card (Fin n → Fin m → K) : ℂ) = 1 := by
    rw [← mul_inv, sqrt_card_sq]
    exact inv_mul_cancel₀ (card_ne_zero' (K := K) (n := n) (m := m))
  calc s⁻¹ * s⁻¹ * ((∑ i, f i * conj (f i)) * (Fintype.card (Fin n → Fin m → K) : ℂ))
      = (s⁻¹ * s⁻¹ * (Fintype.card (Fin n → Fin m → K) : ℂ)) * ∑ i, f i * conj (f i) := by ring
    _ = ∑ u, f u * conj (f u) := by rw [hss, one_mul]

lemma nsq_fourier (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    nsq (fourier ψ f) = nsq f := by
  rw [nsq_eq_re, nsq_eq_re, fourier_parseval_c ψ hψ]

lemma ifourier_eq_conj (g : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) :
    ifourier ψ g c = conj (fourier ψ (fun e => conj (g e)) c) := by
  unfold ifourier fourier
  rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [map_mul, Complex.conj_conj, Complex.conj_conj, chiW_comm]

lemma nsq_ifourier (hψ : ∃ a, ψ a ≠ 1) (g : (Fin n → Fin m → K) → ℂ) :
    nsq (ifourier ψ g) = nsq g := by
  have h1 : nsq (ifourier ψ g) = nsq (fourier ψ (fun e => conj (g e))) := by
    unfold nsq
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [ifourier_eq_conj, Complex.normSq_conj]
  rw [h1, nsq_fourier ψ hψ]
  unfold nsq
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Complex.normSq_conj]

lemma fourier_add (f g : (Fin n → Fin m → K) → ℂ) :
    fourier ψ (f + g) = fourier ψ f + fourier ψ g := by
  funext e; unfold fourier
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ifourier_add (f g : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (f + g) = ifourier ψ f + ifourier ψ g := by
  funext e; unfold ifourier
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ifourier_sub (f g : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (f - g) = ifourier ψ f - ifourier ψ g := by
  funext e; unfold ifourier
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end fourier

section duality

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}

/-- The dual code as a finset, as in `CodeParameters.dual`. -/
def dualSet (C : Finset (Fin n → Fin m → K)) : Finset (Fin n → Fin m → K) :=
  Finset.univ.filter (fun x => ∀ c ∈ C, dotW x c = 0)

lemma mem_dualSet (C : Finset (Fin n → Fin m → K)) (x : Fin n → Fin m → K) :
    x ∈ dualSet C ↔ ∀ c ∈ C, dotW x c = 0 := by
  unfold dualSet; simp

lemma dualSet_add (C : Finset (Fin n → Fin m → K)) {x y : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) (hy : y ∈ dualSet C) : x + y ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_add_left, hx c hc, hy c hc, add_zero]

lemma dualSet_neg (C : Finset (Fin n → Fin m → K)) {x : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) : -x ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_neg_left, hx c hc, neg_zero]

lemma dualSet_sub (C : Finset (Fin n → Fin m → K)) {x y : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) (hy : y ∈ dualSet C) : x - y ∈ dualSet C := by
  rw [sub_eq_add_neg]; exact dualSet_add C hx (dualSet_neg C hy)

lemma dualSet_smul (C : Finset (Fin n → Fin m → K)) (a : K) {x : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) : a • x ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_smul_left, hx c hc, mul_zero]

lemma zero_mem_dualSet (C : Finset (Fin n → Fin m → K)) : (0 : Fin n → Fin m → K) ∈ dualSet C := by
  rw [mem_dualSet]; intro c _; exact dotW_zero_left c

lemma expand_word (c : Fin n → Fin m → K) :
    c = ∑ i, ∑ j, c i j • (Pi.single i (Pi.single j (1 : K)) : Fin n → Fin m → K) := by
  funext i' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [Pi.single_apply, Ne.symm hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _; simp [Pi.single_apply, Ne.symm hi]
  · simp

/-- Separation: a word outside a linear code pairs nontrivially with some dual word. -/
lemma exists_dual_ne (V : Submodule K (Fin n → Fin m → K)) (C : Finset (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (c : Fin n → Fin m → K) (hc : c ∉ C) :
    ∃ x ∈ dualSet C, dotW x c ≠ 0 := by
  have hcV : c ∉ V := fun h => hc ((hC c).mpr h)
  have h := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V c).not.mpr hcV
  have h' : ∃ φ ∈ V.dualAnnihilator, φ c ≠ 0 := by
    by_contra hne
    apply h
    intro φ hφ
    by_contra h0
    exact hne ⟨φ, hφ, h0⟩
  obtain ⟨φ, hφ, hφc⟩ := h'
  set x : Fin n → Fin m → K := fun i j => φ (Pi.single i (Pi.single j (1 : K))) with hx
  have hdot : ∀ c', dotW x c' = φ c' := by
    intro c'
    conv_rhs => rw [expand_word c']
    rw [map_sum]
    unfold dotW
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, hx, mul_comm]
  refine ⟨x, ?_, by rw [hdot]; exact hφc⟩
  rw [mem_dualSet]
  intro c' hc'
  rw [hdot]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ c' ((hC c').mp hc')

variable (ψ : AddChar K ℂ)

/-- Poisson summation over the dual code. -/
lemma sum_dual_chi (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (C : Finset (Fin n → Fin m → K)) (hC : ∀ c, c ∈ C ↔ c ∈ V) (c : Fin n → Fin m → K) :
    ∑ x ∈ dualSet C, chiW ψ x c = if c ∈ C then ((dualSet C).card : ℂ) else 0 := by
  split_ifs with hc
  · have : ∀ x ∈ dualSet C, chiW ψ x c = 1 := by
      intro x hx
      unfold chiW
      rw [(mem_dualSet C x).mp hx c hc, AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl this]; simp
  · obtain ⟨x1, hx1, hne⟩ := exists_dual_ne V C hC c hc
    obtain ⟨a, ha⟩ := hψ
    set x0 := (a / dotW x1 c) • x1 with hx0
    have hx0mem : x0 ∈ dualSet C := dualSet_smul C _ hx1
    have hdot : dotW x0 c = a := by rw [hx0, dotW_smul_left]; field_simp
    have hchi : chiW ψ x0 c ≠ 1 := by unfold chiW; rw [hdot]; exact ha
    have hshift : ∑ x ∈ dualSet C, chiW ψ x c = chiW ψ x0 c * ∑ x ∈ dualSet C, chiW ψ x c := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_nbij' (fun x => x + x0) (fun x => x - x0)
      · intro x hx; exact dualSet_add C hx hx0mem
      · intro x hx; exact dualSet_sub C hx hx0mem
      · intro x _; simp
      · intro x _; simp
      · intro x _; rw [chiW_add_left, mul_comm]
    have h1 : (1 - chiW ψ x0 c) * ∑ x ∈ dualSet C, chiW ψ x c = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hchi
    · exact h

end duality

section ineq

variable {α' : Type*}

lemma normSq_add_ge (a b : ℂ) (θ : ℝ) (hθ : 0 < θ) :
    (1 - θ) * Complex.normSq a - Complex.normSq b / θ ≤ Complex.normSq (a + b) := by
  rw [Complex.normSq_add]
  have hre : -(‖a‖ * ‖b‖) ≤ (a * conj b).re := by
    have h1 := Complex.abs_re_le_norm (a * conj b)
    rw [norm_mul, Complex.norm_conj] at h1
    have := neg_abs_le (a * conj b).re
    linarith
  have ha : Complex.normSq a = ‖a‖^2 := Complex.normSq_eq_norm_sq a
  have hb : Complex.normSq b = ‖b‖^2 := Complex.normSq_eq_norm_sq b
  rw [ha, hb]
  have hx := norm_nonneg a
  have hy := norm_nonneg b
  have key : 2 * (‖a‖ * ‖b‖) ≤ θ * ‖a‖^2 + ‖b‖^2 / θ := by
    have h0 : 0 ≤ (θ * ‖a‖ - ‖b‖)^2 := sq_nonneg _
    rw [div_eq_mul_inv]
    have hθinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
    nlinarith [inv_pos.mpr hθ, sq_nonneg (θ * ‖a‖ - ‖b‖)]
  have h3 : ‖b‖^2 / θ ≥ 0 := by positivity
  nlinarith

lemma normSq_sub_le (a b : ℂ) :
    Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  rw [Complex.normSq_sub]
  have hre : (a * conj b).re ≥ -(‖a‖ * ‖b‖) := by
    have h1 := Complex.abs_re_le_norm (a * conj b)
    rw [norm_mul, Complex.norm_conj] at h1
    have := neg_abs_le (a * conj b).re
    linarith
  have ha : Complex.normSq a = ‖a‖^2 := Complex.normSq_eq_norm_sq a
  have hb : Complex.normSq b = ‖b‖^2 := Complex.normSq_eq_norm_sq b
  rw [ha, hb]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

end ineq

section yz

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

/-- Decode-and-uncompute map (first register projected on zero). -/
noncomputable def Rmap (h : (Fin n → Fin m → K) → ℂ) (y : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ * (if Dec y ∈ dualSet C then h (y - Dec y) else 0)

/-- The ideal state over the dual cosets. -/
noncomputable def psiD (h : (Fin n → Fin m → K) → ℂ) (y : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ * ∑ x ∈ dualSet C, h (y - x)

/-- Error patterns that are decoded correctly for every dual codeword. -/
def GoodE (e : Fin n → Fin m → K) : Prop := ∀ x ∈ dualSet C, Dec (x + e) = x

noncomputable def Tmap (f : (Fin n → Fin m → K) → ℂ) : (Fin n → Fin m → K) → ℂ :=
  ifourier ψ (Rmap C Dec (fourier ψ f))

lemma dual_card_pos : 0 < (dualSet C).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_dualSet C⟩

lemma fiber_card_le (e : Fin n → Fin m → K) :
    (Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card ≤ (dualSet C).card := by
  apply Finset.card_le_card_of_injOn Dec
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    exact hy.2.1
  · intro y hy y' hy' h
    rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
    have h1 : y = e + Dec y := by rw [← hy.2.2]; abel
    have h2 : y' = e + Dec y' := by rw [← hy'.2.2]; abel
    rw [h1, h2, h]

lemma fiber_card_good (e : Fin n → Fin m → K) (he : GoodE C Dec e) :
    (Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card = (dualSet C).card := by
  apply le_antisymm (fiber_card_le C Dec e)
  apply Finset.card_le_card_of_injOn (fun x => x + e)
  · intro x hx
    rw [Finset.mem_coe] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [he x hx]; exact hx
    · rw [he x hx]; simp
  · intro x _ x' _ h
    simpa using h

lemma sum_fiber (F : (Fin n → Fin m → K) → ℝ) :
    ∑ y, (if Dec y ∈ dualSet C then F (y - Dec y) else 0) =
      ∑ e, F e * ((Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun y => y - Dec y)
    (fun y => if Dec y ∈ dualSet C then F (y - Dec y) else 0)]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h1 : y - Dec y = e <;> by_cases h2 : Dec y ∈ dualSet C <;> simp [h1, h2]

lemma nsq_Rmap_eq (h : (Fin n → Fin m → K) → ℂ) :
    nsq (Rmap C Dec h) = ((dualSet C).card : ℝ)⁻¹ *
      ∑ e, Complex.normSq (h e) *
        ((Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card : ℝ) := by
  unfold nsq Rmap
  have hD := dual_card_pos C
  have hs : Complex.normSq (((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹) = ((dualSet C).card : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp_rw [Complex.normSq_mul, hs]
  rw [← Finset.mul_sum, ← sum_fiber C Dec (fun e => Complex.normSq (h e))]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> simp

lemma nsq_Rmap_le (h : (Fin n → Fin m → K) → ℂ) : nsq (Rmap C Dec h) ≤ nsq h := by
  rw [nsq_Rmap_eq]
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  rw [inv_mul_le_iff₀ hD, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  exact_mod_cast fiber_card_le C Dec e

lemma Rmap_eq_psiD (g : (Fin n → Fin m → K) → ℂ) (hg : ∀ e, g e ≠ 0 → GoodE C Dec e) :
    Rmap C Dec g = psiD C g := by
  funext y
  unfold Rmap psiD
  congr 1
  split_ifs with hy
  · rw [Finset.sum_eq_single_of_mem (Dec y) hy]
    intro x hx hne
    by_contra h0
    have := hg _ h0 x hx
    apply hne
    rw [← this]; congr 1; abel
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    by_contra h0
    have := hg _ h0 x hx
    apply hy
    have e1 : x + (y - x) = y := by abel
    rw [e1] at this
    rw [this]; exact hx

lemma nsq_psiD_good (g : (Fin n → Fin m → K) → ℂ) (hg : ∀ e, g e ≠ 0 → GoodE C Dec e) :
    nsq (psiD C g) = nsq g := by
  rw [← Rmap_eq_psiD C Dec g hg, nsq_Rmap_eq]
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  rw [nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases he : g e = 0
  · rw [he]; simp
  · rw [fiber_card_good C Dec e (hg e he)]
    field_simp

lemma ifourier_psiD (h : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) :
    ifourier ψ (psiD C h) c = ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ *
      (∑ x ∈ dualSet C, chiW ψ x c) * ifourier ψ h c := by
  unfold ifourier psiD
  set S : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)
  set s : ℂ := ((Real.sqrt (dualSet C).card : ℝ) : ℂ)
  have key : ∑ y, chiW ψ y c * (s⁻¹ * ∑ x ∈ dualSet C, h (y - x)) =
      s⁻¹ * ∑ x ∈ dualSet C, chiW ψ x c * ∑ e, chiW ψ e c * h e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Fintype.sum_equiv (Equiv.addRight x) (fun e => s⁻¹ * (chiW ψ x c * (chiW ψ e c * h e)))
      (fun y => chiW ψ y c * (s⁻¹ * h (y - x)))]
    intro e
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [chiW_comm ψ (e + x) c, chiW_add_right, chiW_comm ψ c e, chiW_comm ψ c x]
    ring
  rw [key]
  rw [← Finset.sum_mul]
  ring

lemma psiD_add (g b : (Fin n → Fin m → K) → ℂ) : psiD C (g + b) = psiD C g + psiD C b := by
  funext y; unfold psiD; simp [Finset.sum_add_distrib, mul_add]

lemma Rmap_add (g b : (Fin n → Fin m → K) → ℂ) : Rmap C Dec (g + b) = Rmap C Dec g + Rmap C Dec b := by
  funext y; simp only [Rmap, Pi.add_apply]; split_ifs <;> ring

lemma nsq_Tmap_le (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    nsq (Tmap ψ C Dec f) ≤ nsq f := by
  unfold Tmap
  rw [nsq_ifourier ψ hψ]
  calc nsq (Rmap C Dec (fourier ψ f)) ≤ nsq (fourier ψ f) := nsq_Rmap_le C Dec _
    _ = nsq f := nsq_fourier ψ hψ f

lemma nsq_add_ge {α' : Type*} [Fintype α'] (f g : α' → ℂ) (θ : ℝ) (hθ : 0 < θ) :
    (1 - θ) * nsq f - nsq g / θ ≤ nsq (f + g) := by
  unfold nsq
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun x _ => normSq_add_ge (f x) (g x) θ hθ)

lemma nsq_sub_le {α' : Type*} [Fintype α'] (f g : α' → ℂ) : nsq (f - g) ≤ 2 * nsq f + 2 * nsq g := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => normSq_sub_le (f x) (g x))

/-- The Yamakawa–Zhandry post-processing succeeds up to the bad-noise mass. -/
lemma yz_bound (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (τ : (Fin n → Fin m → K) → ℂ) (hτ1 : nsq τ = 1)
    (S : (Fin n → Fin m → K) → Prop) (hS : ∀ c, τ c ≠ 0 → S c) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    (1 - θ)^2 * (1 - nsq (fun e => if GoodE C Dec e then 0 else fourier ψ τ e)) -
        3 * (nsq (fun e => if GoodE C Dec e then 0 else fourier ψ τ e) +
          nsq (psiD C (fun e => if GoodE C Dec e then 0 else fourier ψ τ e))) / θ ≤
      ∑ c, (if c ∈ C ∧ S c then Complex.normSq (Tmap ψ C Dec τ c) else 0) := by
  set hh := fourier ψ τ with hhh
  set b : (Fin n → Fin m → K) → ℂ := fun e => if GoodE C Dec e then 0 else hh e with hb
  set g : (Fin n → Fin m → K) → ℂ := fun e => if GoodE C Dec e then hh e else 0 with hg
  have hgb : hh = g + b := by
    funext e; simp only [hg, hb, Pi.add_apply]; split_ifs <;> simp
  have hgsupp : ∀ e, g e ≠ 0 → GoodE C Dec e := by
    intro e he; by_contra h; apply he; simp [hg, h]
  set w := ifourier ψ (psiD C hh) with hw
  set δ := ifourier ψ (Rmap C Dec b - psiD C b) with hδ
  have hT : Tmap ψ C Dec τ = w + δ := by
    unfold Tmap
    rw [← hhh, hw, hδ, hgb, Rmap_add, Rmap_eq_psiD C Dec g hgsupp, psiD_add, ← ifourier_add]
    congr 1
    funext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hwc : ∀ c, w c ≠ 0 → c ∈ C ∧ S c := by
    intro c hc
    rw [hw, ifourier_psiD, sum_dual_chi ψ hψ V C hC c, hhh, ifourier_fourier ψ hψ] at hc
    by_cases hcC : c ∈ C
    · refine ⟨hcC, hS c ?_⟩
      intro h0; apply hc; rw [h0]; ring
    · exfalso; apply hc; rw [if_neg hcC]; ring
  -- the valid part of w + δ
  have hP : (1 - θ) * nsq w - nsq δ / θ ≤
      ∑ c, (if c ∈ C ∧ S c then Complex.normSq (Tmap ψ C Dec τ c) else 0) := by
    rw [hT]
    have h1 : nsq w = ∑ c, (if c ∈ C ∧ S c then Complex.normSq (w c) else 0) := by
      unfold nsq
      refine Finset.sum_congr rfl (fun c _ => ?_)
      split_ifs with hv
      · rfl
      · by_cases h0 : w c = 0
        · rw [h0]; simp
        · exact absurd (hwc c h0) hv
    have h2 : ∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0) ≤ nsq δ := by
      unfold nsq
      exact Finset.sum_le_sum (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
    rw [h1]
    have h3 : (1 - θ) * (∑ c, (if c ∈ C ∧ S c then Complex.normSq (w c) else 0)) -
        (∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0)) / θ ≤
        ∑ c, (if c ∈ C ∧ S c then Complex.normSq ((w + δ) c) else 0) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun c _ => ?_)
      split_ifs
      · exact normSq_add_ge (w c) (δ c) θ hθ0
      · simp
    have h4 : nsq δ / θ ≥ (∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0)) / θ :=
      div_le_div_of_nonneg_right h2 hθ0.le
    linarith
  -- norms
  have hnw : (1 - θ) * nsq g - nsq (psiD C b) / θ ≤ nsq w := by
    rw [hw, nsq_ifourier ψ hψ, hgb, psiD_add, ← nsq_psiD_good C Dec g hgsupp]
    exact nsq_add_ge _ _ θ hθ0
  have hng : nsq g = 1 - nsq b := by
    have h1 : nsq hh = 1 := by rw [hhh, nsq_fourier ψ hψ, hτ1]
    have h2 : nsq hh = nsq g + nsq b := by
      unfold nsq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [hg, hb]; split_ifs <;> simp
    linarith
  have hnd : nsq δ ≤ 2 * nsq b + 2 * nsq (psiD C b) := by
    rw [hδ, nsq_ifourier ψ hψ]
    have := nsq_sub_le (Rmap C Dec b) (psiD C b)
    have := nsq_Rmap_le C Dec b
    linarith
  have hb0 := nsq_nonneg b
  have hp0 := nsq_nonneg (psiD C b)
  have hθ' : 0 ≤ 1 - θ := by linarith
  have e1 : (1 - θ) * nsq w ≥ (1 - θ) * ((1 - θ) * (1 - nsq b) - nsq (psiD C b) / θ) := by
    rw [← hng]; exact mul_le_mul_of_nonneg_left hnw hθ'
  have e2 : (1 - θ) * (nsq (psiD C b) / θ) ≤ nsq (psiD C b) / θ := by
    have : 0 ≤ nsq (psiD C b) / θ := div_nonneg hp0 hθ0.le
    nlinarith
  have e3 : nsq δ / θ ≤ (2 * nsq b + 2 * nsq (psiD C b)) / θ :=
    div_le_div_of_nonneg_right hnd hθ0.le
  have e4 : 3 * (nsq b + nsq (psiD C b)) / θ = nsq (psiD C b) / θ +
      (2 * nsq b + 2 * nsq (psiD C b)) / θ + nsq b / θ := by ring
  have e5 : 0 ≤ nsq b / θ := div_nonneg hb0 hθ0.le
  nlinarith

end yz



section coord

variable {Al : Type} [Fintype Al] [DecidableEq Al]

/-- The normalized indicator of the ones of a Boolean function. -/
noncomputable def tau1 (h : Al → Bool) (u : Al) : ℝ :=
  if h u = true then (Real.sqrt ((Finset.univ.filter (fun v => h v = true)).card))⁻¹ else 0

lemma tau1_nonneg (h : Al → Bool) (u : Al) : 0 ≤ tau1 h u := by
  unfold tau1; split_ifs <;> positivity

lemma sum_tau1_sq (h : Al → Bool) :
    ∑ u, tau1 h u ^ 2 = if (Finset.univ.filter (fun v => h v = true)).Nonempty then 1 else 0 := by
  set F := Finset.univ.filter (fun v => h v = true) with hF
  have : ∀ u, tau1 h u ^ 2 = if h u = true then ((F.card : ℝ))⁻¹ else 0 := by
    intro u; unfold tau1
    split_ifs
    · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [this]
  rw [← Finset.sum_filter, ← hF, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hne
  · have : (0:ℝ) < F.card := by exact_mod_cast hne.card_pos
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma sum_tau1 (h : Al → Bool) :
    (∑ u, tau1 h u) ^ 2 = ((Finset.univ.filter (fun v => h v = true)).card : ℝ) := by
  set F := Finset.univ.filter (fun v => h v = true) with hF
  have : ∀ u, tau1 h u = if h u = true then (Real.sqrt F.card)⁻¹ else 0 := fun u => rfl
  simp_rw [this]
  rw [← Finset.sum_filter, ← hF, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp
  · have hp : (0:ℝ) < F.card := by exact_mod_cast hpos
    rw [mul_pow, inv_pow, Real.sq_sqrt hp.le]
    field_simp

/-- Precomposition with a permutation of the alphabet. -/
lemma tau1_perm (σ : Equiv.Perm Al) (h : Al → Bool) (u : Al) :
    tau1 (h ∘ σ) u = tau1 h (σ u) := by
  unfold tau1
  have hc : (Finset.univ.filter (fun v => (h ∘ σ) v = true)).card =
      (Finset.univ.filter (fun v => h v = true)).card := by
    apply Finset.card_bij (fun v _ => σ v)
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hv ⊢; exact hv
    · intro v _ v' _ h; exact σ.injective h
    · intro w hw
      refine ⟨σ.symm w, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hw ⊢
      simpa using hw
  rw [hc]; rfl

/-- The pair moments of the normalized indicator. -/
noncomputable def gam (u v : Al) : ℝ := ∑ h : Al → Bool, tau1 h u * tau1 h v

lemma gam_perm (σ : Equiv.Perm Al) (u v : Al) : gam (σ u) (σ v) = gam u v := by
  unfold gam
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have e : (Equiv.arrowCongr σ (Equiv.refl Bool)) h = h ∘ σ.symm := by
    funext x; simp [Equiv.arrowCongr_apply]
  rw [e, tau1_perm, tau1_perm]
  simp

lemma gam_diag (u u' : Al) : gam u u = gam u' u' := by
  have := gam_perm (Equiv.swap u u') u u
  rw [Equiv.swap_apply_left] at this
  exact this.symm

lemma gam_off (u v u' v' : Al) (huv : u ≠ v) (huv' : u' ≠ v') : gam u v = gam u' v' := by
  set σ1 := Equiv.swap u u' with hσ1
  have hv1 : σ1 v ≠ u' := by
    intro h
    have : v = σ1.symm u' := by rw [← h]; simp
    rw [hσ1, Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact huv this.symm
  set σ2 := Equiv.swap (σ1 v) v' with hσ2
  have h1 : (σ1.trans σ2) u = u' := by
    simp only [Equiv.trans_apply, hσ1, Equiv.swap_apply_left]
    rw [hσ2]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hv1) huv'
  have h2 : (σ1.trans σ2) v = v' := by
    simp only [Equiv.trans_apply]
    rw [hσ2, Equiv.swap_apply_left]
  have := gam_perm (σ1.trans σ2) u v
  rw [h1, h2] at this
  exact this.symm

end coord

section coordF

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
variable (ψ : AddChar K ℂ)

def dot1 (a u : Fin m → K) : K := ∑ j, a j * u j

noncomputable def chi1 (a u : Fin m → K) : ℂ := ψ (dot1 a u)

lemma chi1_add_right (a u u' : Fin m → K) : chi1 ψ a (u + u') = chi1 ψ a u * chi1 ψ a u' := by
  unfold chi1 dot1
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl (fun j _ => ?_); simp [mul_add]

lemma chi1_mul_conj (a u : Fin m → K) : chi1 ψ a u * conj (chi1 ψ a u) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold chi1; rw [AddChar.norm_apply]; simp

lemma chi1_neg_right (a u : Fin m → K) : chi1 ψ a (-u) = conj (chi1 ψ a u) := by
  unfold chi1 dot1
  rw [← AddChar.map_neg_eq_conj]; congr 1
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_); simp

lemma chi1_sub_left (a a' u : Fin m → K) :
    chi1 ψ a u * conj (chi1 ψ a' u) = chi1 ψ (a - a') u := by
  unfold chi1 dot1
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_); simp; ring

lemma chi1_zero_left (u : Fin m → K) : chi1 ψ 0 u = 1 := by
  unfold chi1 dot1; simp

lemma exists_chi1_ne (hψ : ∃ a, ψ a ≠ 1) (b : Fin m → K) (hb : b ≠ 0) :
    ∃ w, chi1 ψ b w ≠ 1 := by
  obtain ⟨a, ha⟩ := hψ
  have hex : ∃ j, b j ≠ 0 := by
    by_contra h
    apply hb; funext j; by_contra h'; exact h ⟨j, h'⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨Pi.single j (a / b j), ?_⟩
  unfold chi1 dot1
  rw [Finset.sum_eq_single j]
  · simp; field_simp; exact ha
  · intro j' _ hj'; simp [hj']
  · simp

lemma sum_chi1 (hψ : ∃ a, ψ a ≠ 1) (b : Fin m → K) (hb : b ≠ 0) :
    ∑ u, chi1 ψ b u = 0 := by
  obtain ⟨w, hw⟩ := exists_chi1_ne ψ hψ b hb
  have hshift : ∑ u, chi1 ψ b u = chi1 ψ b w * ∑ u, chi1 ψ b u := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => by
      simp only [Equiv.coe_addLeft]; rw [chi1_add_right])).symm
  have h1 : (1 - chi1 ψ b w) * ∑ u, chi1 ψ b u = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hw
  · exact h

/-- Fourier coefficient of a real function on one coordinate. -/
noncomputable def four1 (f : (Fin m → K) → ℝ) (a : Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ u, conj (chi1 ψ a u) * (f u : ℂ)

lemma four1_shift (h : (Fin m → K) → Bool) (w a : Fin m → K) :
    four1 ψ (tau1 (h ∘ Equiv.addRight w)) a = chi1 ψ a w * four1 ψ (tau1 h) a := by
  unfold four1
  rw [← Equiv.sum_comp (Equiv.subRight w)
    (fun u => conj (chi1 ψ a u) * ((tau1 (h ∘ Equiv.addRight w) u : ℝ) : ℂ))]
  have key : ∀ v, conj (chi1 ψ a ((Equiv.subRight w) v)) *
      ((tau1 (h ∘ Equiv.addRight w) ((Equiv.subRight w) v) : ℝ) : ℂ) =
      chi1 ψ a w * (conj (chi1 ψ a v) * ((tau1 h v : ℝ) : ℂ)) := by
    intro v
    rw [tau1_perm]
    simp only [Equiv.subRight_apply, Equiv.coe_addRight, sub_add_cancel]
    rw [sub_eq_add_neg, chi1_add_right, chi1_neg_right, map_mul, Complex.conj_conj]
    ring
  simp only [key]
  rw [← Finset.mul_sum]
  ring

/-- Different frequencies are uncorrelated over a uniform random Boolean function. -/
lemma sum_four1_cross (hψ : ∃ a, ψ a ≠ 1) (a a' : Fin m → K) (haa : a ≠ a') :
    ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 h) a * conj (four1 ψ (tau1 h) a') = 0 := by
  obtain ⟨w, hw⟩ := exists_chi1_ne ψ hψ (a - a') (sub_ne_zero.mpr haa)
  set X := ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 h) a * conj (four1 ψ (tau1 h) a')
  have hsum : ∀ F : ((Fin m → K) → Bool) → ℂ, ∑ h, F h = ∑ h, F (h ∘ Equiv.addRight w) := by
    intro F
    rw [← Equiv.sum_comp ((Equiv.addRight w).symm.arrowCongr (Equiv.refl Bool)) F]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    congr 1
  have hshift : X = chi1 ψ (a - a') w * X := by
    calc X = ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 (h ∘ Equiv.addRight w)) a *
          conj (four1 ψ (tau1 (h ∘ Equiv.addRight w)) a') := hsum _
      _ = chi1 ψ (a - a') w * X := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [four1_shift, four1_shift, map_mul, ← chi1_sub_left]
          ring
  have h1 : (1 - chi1 ψ (a - a') w) * X = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hw
  · exact h

end coordF

section counts

variable {Al : Type} [Fintype Al] [DecidableEq Al]

/-- Flip one value of a Boolean function. -/
def flipE (u : Al) : Equiv.Perm (Al → Bool) where
  toFun h := Function.update h u (!h u)
  invFun h := Function.update h u (!h u)
  left_inv h := by funext x; by_cases hx : x = u <;> simp [Function.update, hx]
  right_inv h := by funext x; by_cases hx : x = u <;> simp [Function.update, hx]

lemma count_true (u : Al) :
    ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) = 2 ^ Fintype.card Al / 2 := by
  have h1 : ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) =
      ∑ h : Al → Bool, (if h u = true then (0:ℝ) else 1) := by
    rw [← Equiv.sum_comp (flipE u)]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [flipE, Equiv.coe_fn_mk, Function.update_self]
    cases h u <;> simp
  have h2 : ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) +
      ∑ h : Al → Bool, (if h u = true then (0:ℝ) else 1) = 2 ^ Fintype.card Al := by
    rw [← Finset.sum_add_distrib]
    have : ∀ h : Al → Bool, (if h u = true then (1:ℝ) else 0) + (if h u = true then (0:ℝ) else 1) = 1 := by
      intro h; split_ifs <;> simp
    simp_rw [this]
    simp [Fintype.card_fun, Fintype.card_bool]
  linarith

lemma sum_card_true :
    ∑ h : Al → Bool, ((Finset.univ.filter (fun v => h v = true)).card : ℝ) =
      Fintype.card Al * (2 ^ Fintype.card Al / 2) := by
  have : ∀ h : Al → Bool, ((Finset.univ.filter (fun v => h v = true)).card : ℝ) =
      ∑ u, (if h u = true then (1:ℝ) else 0) := by
    intro h; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [count_true]
  simp

end counts

section diag

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
variable (ψ : AddChar K ℂ)

lemma normSq_four1 (f : (Fin m → K) → ℝ) (a : Fin m → K) :
    Complex.normSq (four1 ψ f a) = (Fintype.card (Fin m → K) : ℝ)⁻¹ *
      ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * (f u * f v) := by
  unfold four1
  rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  congr 1
  have hz : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := by
    intro z; rw [Complex.mul_conj]; simp
  rw [hz, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have : conj (chi1 ψ a u) * (f u : ℂ) * (chi1 ψ a v * (f v : ℂ)) =
      (conj (chi1 ψ a u) * chi1 ψ a v) * ((f u * f v : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_mul_ofReal]

/-- The off-zero Fourier mass of a random half-set, averaged over the set. -/
lemma sum_normSq_four1_ne (hψ : ∃ a, ψ a ≠ 1) (a : Fin m → K) (ha : a ≠ 0)
    (u0 v0 : Fin m → K) (huv : u0 ≠ v0) :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) ≤
      2 ^ Fintype.card (Fin m → K) / (2 * ((Fintype.card (Fin m → K) : ℝ) - 1)) := by
  set Q : ℝ := (Fintype.card (Fin m → K) : ℝ) with hQ
  have hQ2 : (2:ℝ) ≤ Q := by
    have : 2 ≤ Fintype.card (Fin m → K) := by
      rw [← Finset.card_univ]
      exact Finset.one_lt_card.mpr ⟨u0, Finset.mem_univ _, v0, Finset.mem_univ _, huv⟩
    rw [hQ]; exact_mod_cast this
  set g1 := gam u0 u0 with hg1
  set g2 := gam u0 v0 with hg2
  have hgam : ∀ u v : Fin m → K, gam u v = if u = v then g1 else g2 := by
    intro u v
    split_ifs with h
    · rw [h, hg1]; exact gam_diag v u0
    · rw [hg2]; exact gam_off u v u0 v0 h huv
  -- the averaged normSq is g1 - g2
  have hsum : ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) = g1 - g2 := by
    simp_rw [normSq_four1]
    rw [← Finset.mul_sum]
    have e1 : ∑ h : (Fin m → K) → Bool, ∑ u, ∑ v,
        (conj (chi1 ψ a u) * chi1 ψ a v).re * (tau1 h u * tau1 h v) =
        ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * gam u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold gam
      rw [Finset.mul_sum]
    rw [e1]
    simp_rw [hgam]
    have e2 : ∀ u v : Fin m → K, (conj (chi1 ψ a u) * chi1 ψ a v).re * (if u = v then g1 else g2) =
        (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 +
          (if u = v then (g1 - g2) else 0) := by
      intro u v
      split_ifs with h
      · rw [h, mul_comm (conj (chi1 ψ a v)), chi1_mul_conj]; simp
      · ring
    simp_rw [e2, Finset.sum_add_distrib]
    have e3 : ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 = 0 := by
      have : ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 =
          ((∑ u, conj (chi1 ψ a u)) * (∑ v, chi1 ψ a v)).re * g2 := by
        rw [Finset.sum_mul_sum, Complex.re_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Complex.re_sum, Finset.sum_mul]
      rw [this, sum_chi1 ψ hψ a ha]; simp
    rw [e3, zero_add]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← hQ]
    field_simp
  -- moment identities
  have hdiag : Q * g1 = ∑ h : (Fin m → K) → Bool,
      (if (Finset.univ.filter (fun v => h v = true)).Nonempty then (1:ℝ) else 0) := by
    have : ∑ u : Fin m → K, gam u u = Q * g1 := by
      simp_rw [fun u => hgam u u, if_true]; simp [hQ]
    rw [← this]
    unfold gam
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← sum_tau1_sq]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  have htot : Q * g1 + (Q * Q - Q) * g2 = Q * (2 ^ Fintype.card (Fin m → K) / 2) := by
    have h1 : ∑ u : Fin m → K, ∑ v : Fin m → K, gam u v = Q * g1 + (Q * Q - Q) * g2 := by
      simp_rw [hgam]
      have : ∀ u : Fin m → K, ∑ v, (if u = v then g1 else g2) = g1 + (Q - 1) * g2 := by
        intro u
        have : ∀ v : Fin m → K, (if u = v then g1 else g2) = g2 + (if u = v then g1 - g2 else 0) := by
          intro v; split_ifs <;> ring
        simp_rw [this, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [← hQ]; ring
      simp_rw [this]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hQ]; ring
    have h2 : ∑ u : Fin m → K, ∑ v : Fin m → K, gam u v = Q * (2 ^ Fintype.card (Fin m → K) / 2) := by
      unfold gam
      have : ∑ u : Fin m → K, ∑ v : Fin m → K, ∑ h : (Fin m → K) → Bool, tau1 h u * tau1 h v =
          ∑ h : (Fin m → K) → Bool, (∑ u, tau1 h u) ^ 2 := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl (fun (u : Fin m → K) _ => Finset.sum_comm)]
        exact Finset.sum_comm
      rw [this]
      simp_rw [sum_tau1]
      rw [sum_card_true]
    linarith
  have hN : ∑ h : (Fin m → K) → Bool,
      (if (Finset.univ.filter (fun v => h v = true)).Nonempty then (1:ℝ) else 0) ≤
        2 ^ Fintype.card (Fin m → K) := by
    calc _ ≤ ∑ _h : (Fin m → K) → Bool, (1:ℝ) :=
          Finset.sum_le_sum (fun h _ => by split_ifs <;> norm_num)
      _ = 2 ^ Fintype.card (Fin m → K) := by simp [Fintype.card_fun, Fintype.card_bool]
  rw [hsum]
  have hQ1 : 0 < Q - 1 := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hg2' : (Q * Q - Q) * g2 = Q * (2 ^ Fintype.card (Fin m → K) / 2) - Q * g1 := by linarith
  have hg1' : Q * g1 ≤ 2 ^ Fintype.card (Fin m → K) := by rw [hdiag]; exact hN
  -- (g1 - g2) * 2(Q-1) * Q = 2((Q-1) Q g1 - (Q^2-Q) g2) = 2(Q^2 g1 - Q 2^Q/2) ≤ ... 
  have hQpos : 0 < Q := by linarith
  have key : (g1 - g2) * (2 * (Q - 1)) * Q = 2 * Q * (Q * g1) - Q * 2 ^ Fintype.card (Fin m → K) := by
    have : (g1 - g2) * (2 * (Q - 1)) * Q = 2 * ((Q * Q - Q) * g1) - 2 * ((Q * Q - Q) * g2) := by ring
    rw [this, hg2']; ring
  have : (g1 - g2) * (2 * (Q - 1)) * Q ≤ 2 ^ Fintype.card (Fin m → K) * Q := by
    rw [key]; nlinarith
  exact le_of_mul_le_mul_right this hQpos

end diag



section expect

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ)

lemma sum_normSq_four1_zero :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) 0) =
      2 ^ Fintype.card (Fin m → K) / 2 := by
  simp_rw [normSq_four1]
  rw [← Finset.mul_sum]
  have : ∀ h : (Fin m → K) → Bool, ∑ u, ∑ v,
      (conj (chi1 ψ (0 : Fin m → K) u) * chi1 ψ 0 v).re * (tau1 h u * tau1 h v) =
      ((Finset.univ.filter (fun v => h v = true)).card : ℝ) := by
    intro h
    rw [← sum_tau1, sq, Finset.sum_mul_sum]
    simp [chi1_zero_left]
  simp_rw [this]
  rw [sum_card_true]
  have : (0:ℝ) < Fintype.card (Fin m → K) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The per-coordinate noise law of Proposition 7: mass 1/2 at zero. -/
noncomputable def noiseW (a : Fin m → K) : ℝ :=
  if a = 0 then 1 / 2 else 1 / (2 * ((Fintype.card (Fin m → K) : ℝ) - 1))

lemma sum_normSq_four1_le (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (a : Fin m → K) :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) ≤
      2 ^ Fintype.card (Fin m → K) * noiseW a := by
  unfold noiseW
  split_ifs with ha
  · rw [ha, sum_normSq_four1_zero]; ring_nf; rfl
  · have hu : (Pi.single ⟨0, hm⟩ (1 : K) : Fin m → K) ≠ 0 := by
      intro h; have := congrFun h ⟨0, hm⟩; simp at this
    have := sum_normSq_four1_ne ψ hψ a ha (Pi.single ⟨0, hm⟩ (1 : K)) 0 hu
    rw [mul_one_div]; exact this

lemma addChar_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]

lemma chiW_prod (e c : Fin n → Fin m → K) : chiW ψ e c = ∏ i, chi1 ψ (e i) (c i) := by
  unfold chiW dotW chi1 dot1
  rw [addChar_sum]

lemma sqrt_card_pow :
    Real.sqrt (Fintype.card (Fin n → Fin m → K)) = (Real.sqrt (Fintype.card (Fin m → K))) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [show ((Fintype.card (Fin m → K) : ℝ)) ^ n =
      ((Real.sqrt (Fintype.card (Fin m → K))) ^ n) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)

/-- The product state of the selected copies. -/
noncomputable def tauH (H : Fin n × (Fin m → K) → Bool) (c : Fin n → Fin m → K) : ℂ :=
  ∏ i, ((tau1 (fun a => H (i, a)) (c i) : ℝ) : ℂ)

lemma fourier_tauH (H : Fin n × (Fin m → K) → Bool) (e : Fin n → Fin m → K) :
    fourier ψ (tauH H) e = ∏ i, four1 ψ (tau1 (fun a => H (i, a))) (e i) := by
  unfold fourier tauH four1
  rw [Finset.prod_mul_distrib, sqrt_card_pow]
  congr 1
  · push_cast; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [chiW_prod, map_prod, ← Finset.prod_mul_distrib]

lemma sum_oracle_prod (G : Fin n → ((Fin m → K) → Bool) → ℂ) :
    ∑ H : Fin n × (Fin m → K) → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) (Fin m → K) Bool) _ _ (fun H => rfl)

lemma sum_oracle_prod_real (G : Fin n → ((Fin m → K) → Bool) → ℝ) :
    ∑ H : Fin n × (Fin m → K) → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) (Fin m → K) Bool) _ _ (fun H => rfl)

lemma sum_cross_oracle (hψ : ∃ a, ψ a ≠ 1) (e e' : Fin n → Fin m → K) (hee : e ≠ e') :
    ∑ H : Fin n × (Fin m → K) → Bool,
      fourier ψ (tauH H) e * conj (fourier ψ (tauH H) e') = 0 := by
  simp_rw [fourier_tauH, map_prod, ← Finset.prod_mul_distrib]
  rw [sum_oracle_prod (fun i h => four1 ψ (tau1 h) (e i) * conj (four1 ψ (tau1 h) (e' i)))]
  have hex : ∃ i, e i ≠ e' i := by
    by_contra h; apply hee; funext i; by_contra h'; exact h ⟨i, h'⟩
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sum_four1_cross ψ hψ (e i) (e' i) hi)

/-- The product noise weight. -/
noncomputable def noiseWW (e : Fin n → Fin m → K) : ℝ := ∏ i, noiseW (e i)

lemma sum_diag_oracle (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (e : Fin n → Fin m → K) :
    ∑ H : Fin n × (Fin m → K) → Bool, Complex.normSq (fourier ψ (tauH H) e) ≤
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) * noiseWW e := by
  simp_rw [fourier_tauH, map_prod]
  rw [sum_oracle_prod_real (fun i h => Complex.normSq (four1 ψ (tau1 h) (e i)))]
  have hcard : (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) =
      ∏ _i : Fin n, (2:ℝ) ^ Fintype.card (Fin m → K) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← pow_mul, mul_comm]
  rw [hcard, noiseWW, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _; exact Finset.sum_nonneg (fun h _ => Complex.normSq_nonneg _)
  · intro i _; exact sum_normSq_four1_le ψ hψ hm (e i)

end expect

section expect2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

/-- The bad part of the Fourier transform of the selected state. -/
noncomputable def bH (H : Fin n × (Fin m → K) → Bool) (e : Fin n → Fin m → K) : ℂ :=
  if GoodE C Dec e then 0 else fourier ψ (tauH H) e

lemma sum_nsq_bH (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) :
    ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) ≤
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) *
        ∑ e, (if GoodE C Dec e then 0 else noiseWW e) := by
  unfold nsq bH
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  split_ifs with he
  · simp
  · exact sum_diag_oracle ψ hψ hm e

lemma sum_cross_bH (hψ : ∃ a, ψ a ≠ 1) (e e' : Fin n → Fin m → K) (hee : e ≠ e') :
    ∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H e * conj (bH ψ C Dec H e') = 0 := by
  unfold bH
  by_cases h1 : GoodE C Dec e
  · simp [h1]
  · by_cases h2 : GoodE C Dec e'
    · simp [h2]
    · simp only [h1, h2, if_false]
      exact sum_cross_oracle ψ hψ e e' hee

lemma sum_nsq_psiD_bH (hψ : ∃ a, ψ a ≠ 1) :
    ∑ H : Fin n × (Fin m → K) → Bool, nsq (psiD C (bH ψ C Dec H)) =
      ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) := by
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  have hz : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := by
    intro z; rw [Complex.mul_conj]; simp
  have h1 : ∀ H : Fin n × (Fin m → K) → Bool, nsq (psiD C (bH ψ C Dec H)) =
      ((dualSet C).card : ℝ)⁻¹ * ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
        (bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re := by
    intro H
    unfold nsq psiD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _), hz, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.re_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have h2 : ∑ H : Fin n × (Fin m → K) → Bool, ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
      (bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re =
      ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
        (∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Complex.re_sum]
  rw [h2]
  have h3 : ∀ y, ∀ x ∈ dualSet C, ∑ x' ∈ dualSet C,
      (∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re =
      ∑ H : Fin n × (Fin m → K) → Bool, Complex.normSq (bH ψ C Dec H (y - x)) := by
    intro y x hx
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun H _ => ?_)
      rw [hz]
    · intro x' _ hne
      rw [sum_cross_bH ψ C Dec hψ (y - x) (y - x') (by
        intro h; apply hne; have := congrArg (fun z => y - z) h; simpa using this.symm)]
      simp
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x hx => h3 y x hx))]
  rw [Finset.sum_comm]
  have h4 : ∀ x ∈ dualSet C, ∑ y, ∑ H : Fin n × (Fin m → K) → Bool,
      Complex.normSq (bH ψ C Dec H (y - x)) =
      ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) := by
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    unfold nsq
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => rfl)
  rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul]
  field_simp

end expect2

section tlin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

lemma fourier_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    fourier ψ (a • f) = a • fourier ψ f := by
  funext e; unfold fourier
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => by ring)

lemma ifourier_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (a • f) = a • ifourier ψ f := by
  funext e; unfold ifourier
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => by ring)

lemma Rmap_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    Rmap C Dec (a • f) = a • Rmap C Dec f := by
  funext y; simp only [Rmap, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma Tmap_add (f g : (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (f + g) = Tmap ψ C Dec f + Tmap ψ C Dec g := by
  unfold Tmap; rw [fourier_add, Rmap_add, ifourier_add]

lemma Tmap_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (a • f) = a • Tmap ψ C Dec f := by
  unfold Tmap; rw [fourier_smul, Rmap_smul, ifourier_smul]

lemma Tmap_zero : Tmap ψ C Dec 0 = 0 := by
  have := Tmap_smul ψ C Dec 0 0
  simpa using this

lemma Tmap_sum (s : Finset (Fin n → Fin m → K)) (f : (Fin n → Fin m → K) → (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (∑ w ∈ s, f w) = ∑ w ∈ s, Tmap ψ C Dec (f w) := by
  induction s using Finset.cons_induction with
  | empty => simp [Tmap_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Tmap_add, ih]

/-- The matrix of the post-processing map. -/
noncomputable def Tmat : Matrix (Fin n → Fin m → K) (Fin n → Fin m → K) ℂ :=
  fun c w => Tmap ψ C Dec (Pi.single w 1) c

lemma Tmat_mulVec (v : (Fin n → Fin m → K) → ℂ) : Tmat ψ C Dec *ᵥ v = Tmap ψ C Dec v := by
  have hv : v = ∑ w, v w • (Pi.single w 1 : (Fin n → Fin m → K) → ℂ) := by
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [Tmap_sum]
  funext c
  simp only [Matrix.mulVec, dotProduct, Tmat, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Tmap_smul]; simp [mul_comm]

lemma Tmat_contraction (hψ : ∃ a, ψ a ≠ 1) (v : (Fin n → Fin m → K) → ℂ) :
    ∑ c, Complex.normSq ((Tmat ψ C Dec *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w) := by
  rw [Tmat_mulVec]
  exact nsq_Tmap_le ψ C Dec hψ v

end tlin



section reg

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' : ℕ}

/-- Registers: slot-0 data, the other data copies, and one ancilla per copy. -/
abbrev RegX (n k' : ℕ) (Al : Type) := (Fin n → Fin k' → Al) × (Fin n → Fin (k' + 1) → Bool)
abbrev Reg (n k' : ℕ) (Al : Type) := (Fin n → Al) × RegX n k' Al

/-- Data of copy `j` of coordinate `i`. -/
def dat (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) : Al :=
  Fin.cases (r.1 i) (fun j' => r.2.1 i j') j

lemma dat_zero (r : Reg n k' Al) (i : Fin n) : dat r i 0 = r.1 i := rfl
lemma dat_succ (r : Reg n k' Al) (i : Fin n) (j' : Fin k') : dat r i j'.succ = r.2.1 i j' := rfl

lemma reg_ext {r r' : Reg n k' Al} (h : ∀ i j, dat r i j = dat r' i j) (hz : r.2.2 = r'.2.2) :
    r = r' := by
  obtain ⟨w, x1, z⟩ := r
  obtain ⟨w', x1', z'⟩ := r'
  simp only at hz
  have hw : w = w' := funext fun i => h i 0
  have hx : x1 = x1' := funext fun i => funext fun j' => h i j'.succ
  rw [hw, hx, hz]

/-- The selected copy: some copy whose ancilla reads one, if there is any. -/
noncomputable def jsel (z : Fin (k' + 1) → Bool) : Fin (k' + 1) :=
  if h : ∃ j, z j = true then h.choose else 0

lemma jsel_spec (z : Fin (k' + 1) → Bool) (h : ∃ j, z j = true) : z (jsel z) = true := by
  unfold jsel; rw [dif_pos h]; exact h.choose_spec

noncomputable def swp (z : Fin (k' + 1) → Bool) : Equiv.Perm (Fin (k' + 1)) := Equiv.swap 0 (jsel z)

/-- Move the selected copy of every coordinate into slot 0. -/
noncomputable def selV (r : Reg n k' Al) : Reg n k' Al :=
  (fun i => dat r i (swp (r.2.2 i) 0), fun i j' => dat r i (swp (r.2.2 i) j'.succ), r.2.2)

lemma dat_selV (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) :
    dat (selV r) i j = dat r i (swp (r.2.2 i) j) := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j' => rfl

lemma selV_selV (r : Reg n k' Al) : selV (selV r) = r := by
  apply reg_ext
  · intro i j
    rw [dat_selV, dat_selV]
    have : (selV r).2.2 = r.2.2 := rfl
    rw [this]
    unfold swp
    rw [Equiv.swap_apply_self]
  · rfl

noncomputable def selE : Equiv.Perm (Reg n k' Al) := ⟨selV, selV, selV_selV, selV_selV⟩

/-- Ancilla pattern with a success in every coordinate. -/
def goodZ (z : Fin n → Fin (k' + 1) → Bool) : Prop := ∀ i, ∃ j, z i j = true

/-- The state after the pass, up to the normalization `c0`. -/
noncomputable def ind (H : Fin n × Al → Bool) (r : Reg n k' Al) : ℝ :=
  ∏ i, ∏ j, (if r.2.2 i j = H (i, dat r i j) then (1:ℝ) else 0)

lemma ind_selV_good (H : Fin n × Al → Bool) (r : Reg n k' Al) (hz : goodZ r.2.2) :
    ind H (selV r) = (∏ i, (if H (i, r.1 i) = true then (1:ℝ) else 0)) *
      ∏ i, ∏ j' : Fin k', (if r.2.2 i (swp (r.2.2 i) j'.succ) = H (i, r.2.1 i j') then (1:ℝ) else 0) := by
  unfold ind
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hsel : (selV r).2.2 = r.2.2 := rfl
  simp_rw [hsel, dat_selV]
  rw [← Equiv.prod_comp (swp (r.2.2 i))
    (fun x => if r.2.2 i x = H (i, dat r i (swp (r.2.2 i) x)) then (1:ℝ) else 0)]
  simp only [swp, Equiv.swap_apply_self]
  rw [Fin.prod_univ_succ]
  congr 1
  have h0 : (Equiv.swap (0 : Fin (k' + 1)) (jsel (r.2.2 i))) 0 = jsel (r.2.2 i) :=
    Equiv.swap_apply_left _ _
  rw [h0, jsel_spec _ (hz i), dat_zero]
  by_cases hH : H (i, r.1 i) = true <;> simp [hH]
/-- One stream item flips the ancillas of the copies holding that address. -/
def flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) : Reg n k' Al :=
  (r.1, r.2.1, fun i j => xor (r.2.2 i j) (b && decide (i = u.1 ∧ dat r i j = u.2)))

lemma dat_flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) :
    dat (flipF u b r) i j = dat r i j := rfl

lemma flipF_flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) : flipF u b (flipF u b r) = r := by
  apply reg_ext
  · intro i j; rfl
  · funext i j
    show xor (xor (r.2.2 i j) (b && decide (i = u.1 ∧ dat r i j = u.2)))
      (b && decide (i = u.1 ∧ dat (flipF u b r) i j = u.2)) = r.2.2 i j
    rw [dat_flipF]
    generalize decide (i = u.1 ∧ dat r i j = u.2) = d
    cases r.2.2 i j <;> cases b <;> cases d <;> rfl

def flipP (u : Fin n × Al) (b : Bool) : Equiv.Perm (Reg n k' Al) :=
  ⟨flipF u b, flipF u b, flipF_flipF u b, flipF_flipF u b⟩

/-- Ancillas after the items in `A` have been read. -/
noncomputable def stA (H : Fin n × Al → Bool) (A : Finset (Fin n × Al)) (r : Reg n k' Al) : ℝ :=
  ∏ i, ∏ j, (if r.2.2 i j = (decide ((i, dat r i j) ∈ A) && H (i, dat r i j)) then (1:ℝ) else 0)

lemma stA_insert (H : Fin n × Al → Bool) (A : Finset (Fin n × Al)) (u : Fin n × Al) (hu : u ∉ A)
    (r : Reg n k' Al) : stA H (insert u A) r = stA H A (flipF u (H u) r) := by
  unfold stA
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  have hz' : (flipF u (H u) r).2.2 i j = xor (r.2.2 i j) (H u && decide (i = u.1 ∧ dat r i j = u.2)) :=
    rfl
  rw [dat_flipF, hz']
  by_cases hv : (i, dat r i j) = u
  · have h1 : decide (i = u.1 ∧ dat r i j = u.2) = true := by
      rw [← hv]; simp
    have h2 : (i, dat r i j) ∈ insert u A := by rw [hv]; exact Finset.mem_insert_self _ _
    have h3 : (i, dat r i j) ∉ A := by rw [hv]; exact hu
    have hHu : H u = H (i, dat r i j) := by rw [hv]
    rw [h1, hHu, decide_eq_true h2, decide_eq_false h3]
    cases r.2.2 i j <;> cases H (i, dat r i j) <;> simp
  · have h1 : decide (i = u.1 ∧ dat r i j = u.2) = false := by
      simp only [decide_eq_false_iff_not, not_and]
      intro hi hd; exact hv (Prod.ext hi hd)
    have h2 : ((i, dat r i j) ∈ insert u A) ↔ ((i, dat r i j) ∈ A) := by
      rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hv, Or.inr⟩
    rw [h1, Bool.and_false, Bool.xor_false]
    simp only [h2]

lemma stA_univ (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H Finset.univ r = ind H r := by
  unfold stA ind; simp

lemma stA_empty (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H ∅ r = if r.2.2 = (fun _ _ => false) then 1 else 0 := by
  unfold stA
  simp only [Finset.notMem_empty, decide_false, Bool.false_and]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, j, hij⟩ : ∃ i j, r.2.2 i j ≠ false := by
      by_contra hc
      apply h; funext i j
      by_contra h'
      exact hc ⟨i, j, h'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij]))

lemma sum_ind (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, ind H r = (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) := by
  have e : ∀ (w : Fin n → Al) (x1 : Fin n → Fin k' → Al),
      ∑ z : Fin n → Fin (k' + 1) → Bool, ind H (w, x1, z) = 1 := by
    intro w x1
    unfold ind
    rw [show (∑ z : Fin n → Fin (k' + 1) → Bool, ∏ i, ∏ j,
        (if z i j = H (i, dat ((w, x1, z) : Reg n k' Al) i j) then (1:ℝ) else 0)) =
        ∑ z : Fin n → Fin (k' + 1) → Bool, ∏ i, ∏ j,
        (if z i j = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0)
      from rfl]
    rw [← Fintype.prod_sum (fun i (zi : Fin (k' + 1) → Bool) => ∏ j,
      (if zi j = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro i _
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      (if b = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    cases H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) <;> simp
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [e]
  simp [Fintype.card_prod]

lemma ind_sq (H : Fin n × Al → Bool) (r : Reg n k' Al) : ind H r ^ 2 = ind H r := by
  unfold ind
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma ind_nonneg (H : Fin n × Al → Bool) (r : Reg n k' Al) : 0 ≤ ind H r := by
  unfold ind
  exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => by split_ifs <;> norm_num))

lemma selV_z (r : Reg n k' Al) : (selV r).2.2 = r.2.2 := rfl

/-- Data registers are all copies. -/
def datE : (Fin n → Al) × (Fin n → Fin k' → Al) ≃ (Fin n → Fin (k' + 1) → Al) where
  toFun d := fun i => Fin.cases (d.1 i) (fun j' => d.2 i j')
  invFun D := (fun i => D i 0, fun i j' => D i j'.succ)
  left_inv d := by ext <;> rfl
  right_inv D := by
    funext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => rfl

lemma ind_sum_z (H : Fin n × Al → Bool) (i : Fin n) (w : Fin n → Al) (x1 : Fin n → Fin k' → Al) :
    ∑ z : Fin n → Fin (k' + 1) → Bool,
      (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ j, (if H (i, datE (w, x1) i j) = false then (1:ℝ) else 0) := by
  have e1 : ∀ z : Fin n → Fin (k' + 1) → Bool,
      (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ i', ∏ j, ((if z i' j = H (i', datE (w, x1) i' j) then (1:ℝ) else 0) *
        (if i' = i then (if z i' j = false then 1 else 0) else 1)) := by
    intro z
    have hchi : (∏ i', ∏ j, (if i' = i then (if z i' j = false then (1:ℝ) else 0) else 1)) =
        if ∀ j, z i j = false then 1 else 0 := by
      rw [Finset.prod_eq_single i]
      · simp only [if_true]
        rw [Finset.prod_boole]; simp
      · intro i' _ hi'; simp [hi']
      · simp
    simp_rw [Finset.prod_mul_distrib]
    rw [hchi]
    have hd : ∀ i' j, dat ((w, x1, z) : Reg n k' Al) i' j = datE (w, x1) i' j := fun _ _ => rfl
    unfold ind
    simp_rw [hd]
    split_ifs <;> ring
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun i' (zi : Fin (k' + 1) → Bool) => ∏ j,
    ((if zi j = H (i', datE (w, x1) i' j) then (1:ℝ) else 0) *
      (if i' = i then (if zi j = false then 1 else 0) else 1)))]
  rw [Finset.prod_eq_single i]
  · simp only [if_true]
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      ((if b = H (i, datE (w, x1) i j) then (1:ℝ) else 0) * (if b = false then 1 else 0)))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_bool]
    cases H (i, datE (w, x1) i j) <;> simp
  · intro i' _ hi'
    simp only [hi', if_false, mul_one]
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      (if b = H (i', datE (w, x1) i' j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    cases H (i', datE (w, x1) i' j) <;> simp
  · simp

/-- The mass with no success in coordinate `i`. -/
lemma bad_coord_mass (H : Fin n × Al → Bool) (i : Fin n) :
    ∑ r : Reg n k' Al, (if ∀ j, r.2.2 i j = false then ind H r else 0) =
      ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have e2 : ∀ (w : Fin n → Al) (x1 : Fin n → Fin k' → Al),
      ∑ z : Fin n → Fin (k' + 1) → Bool,
        (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ i', ∏ j, (if i' = i then (if H (i', datE (w, x1) i' j) = false then (1:ℝ) else 0) else 1) := by
    intro w x1
    rw [ind_sum_z, Finset.prod_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · simp
  simp_rw [e2]
  rw [← Fintype.sum_prod_type' (f := fun w x1 => ∏ i', ∏ j,
    (if i' = i then (if H (i', datE (w, x1) i' j) = false then (1:ℝ) else 0) else 1))]
  rw [← Equiv.sum_comp datE.symm]
  have e3 : ∀ D : Fin n → Fin (k' + 1) → Al, datE (datE.symm D) = D := fun D => datE.apply_symm_apply D
  simp only [Prod.mk.eta, e3]
  rw [← Fintype.prod_sum (fun i' (Di : Fin (k' + 1) → Al) => ∏ j,
    (if i' = i then (if H (i', Di j) = false then (1:ℝ) else 0) else 1))]
  refine Finset.prod_congr rfl (fun i' _ => ?_)
  rw [← Fintype.prod_sum (fun j (a : Al) =>
    (if i' = i then (if H (i', a) = false then (1:ℝ) else 0) else 1))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs with hi'
  · rw [hi', Finset.card_filter]; push_cast; rfl
  · simp

lemma half_one_add_exp_le (x : ℝ) : (1 + Real.exp (-x)) / 2 ≤ Real.exp (-x / 2 + x^2 / 8) := by
  have ha : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
  have hb : Real.exp (-x / 2) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (1 + Real.exp (-x)) / 2 = Real.exp (-x / 2) * Real.cosh (x / 2) := by
    rw [Real.cosh_eq]
    calc (1 + Real.exp (-x)) / 2
        = (Real.exp (-x / 2) * Real.exp (x / 2) + Real.exp (-x / 2) * Real.exp (-(x / 2))) / 2 := by
          rw [ha, hb]
      _ = Real.exp (-x / 2) * ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2) := by ring
  rw [h1, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := Real.cosh_le_exp_half_sq (x / 2)
  have e3 : (x / 2) ^ 2 / 2 = x^2 / 8 := by ring
  rw [e3] at this; exact this

lemma sum_exp_card (c : ℝ) :
    ∑ h : Al → Bool, Real.exp (-c * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) =
      (1 + Real.exp (-c)) ^ Fintype.card Al := by
  have e : ∀ h : Al → Bool, Real.exp (-c * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) =
      ∏ u, (if h u = true then Real.exp (-c) else 1) := by
    intro h
    rw [Finset.card_filter]; push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    split_ifs <;> simp
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (u : Al) (b : Bool) => if b = true then Real.exp (-c) else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.sum_bool]
  simp [add_comm]

/-- Averaged probability that `k` independent copies all miss a random half-set. -/
lemma avg_miss_le (k : ℕ) (hQ : 0 < Fintype.card Al) :
    ∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k ≤
      2 ^ Fintype.card Al * (Fintype.card Al : ℝ) ^ k *
        Real.exp (-(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Fintype.card Al)) := by
  set Q : ℝ := (Fintype.card Al : ℝ) with hQd
  have hQ0 : 0 < Q := by rw [hQd]; exact_mod_cast hQ
  have hmiss : ∀ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) =
      Q - ((Finset.univ.filter (fun a => h a = true)).card : ℝ) := by
    intro h
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Al))
      (fun a => h a = true)
    rw [Finset.card_univ] at this
    have e : (Finset.univ.filter (fun a => ¬ h a = true)) = Finset.univ.filter (fun a => h a = false) := by
      ext a; simp
    rw [e] at this
    rw [hQd]; push_cast [← this]; ring
  have hbound : ∀ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k ≤
      Q ^ k * Real.exp (-((k : ℝ) / Q) * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) := by
    intro h
    set K : ℝ := ((Finset.univ.filter (fun a => h a = true)).card : ℝ)
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hKQ : K ≤ Q := by
      have := hmiss h
      have : (0:ℝ) ≤ ((Finset.univ.filter (fun a => h a = false)).card : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hmiss h]
    have h1 : Q - K = Q * (1 - K / Q) := by field_simp
    have h2 : 0 ≤ 1 - K / Q := by rw [sub_nonneg, div_le_one hQ0]; exact hKQ
    have h3 : 1 - K / Q ≤ Real.exp (-(K / Q)) := by
      have := Real.add_one_le_exp (-(K / Q)); linarith
    rw [h1, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hQ0.le k)
    calc (1 - K / Q) ^ k ≤ Real.exp (-(K / Q)) ^ k := pow_le_pow_left₀ h2 h3 k
      _ = Real.exp (-((k : ℝ) / Q) * K) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc ∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k
      ≤ ∑ h : Al → Bool, Q ^ k *
          Real.exp (-((k : ℝ) / Q) * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) :=
        Finset.sum_le_sum (fun h _ => hbound h)
    _ = Q ^ k * (1 + Real.exp (-((k : ℝ) / Q))) ^ Fintype.card Al := by
        rw [← Finset.mul_sum, sum_exp_card]
    _ = Q ^ k * 2 ^ Fintype.card Al * ((1 + Real.exp (-((k : ℝ) / Q))) / 2) ^ Fintype.card Al := by
        rw [div_pow]; field_simp
    _ ≤ Q ^ k * 2 ^ Fintype.card Al *
          Real.exp (-((k : ℝ) / Q) / 2 + ((k : ℝ) / Q) ^ 2 / 8) ^ Fintype.card Al := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (half_one_add_exp_le _) _
    _ = 2 ^ Fintype.card Al * Q ^ k *
          Real.exp (-(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Q)) := by
        rw [← Real.exp_nat_mul]
        rw [show ((Fintype.card Al : ℕ) : ℝ) = Q from rfl]
        have : Q * (-((k : ℝ) / Q) / 2 + ((k : ℝ) / Q) ^ 2 / 8) = -(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Q) := by
          field_simp
        rw [this]; ring

end reg



section mats

variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

/-- Permutation unitary: `(permU σ φ) x = φ (σ⁻¹ x)`. -/
def permU (σ : Equiv.Perm R) : Matrix R R ℂ := Matrix.of fun x y => if y = σ.symm x then 1 else 0

lemma permU_unitary (σ : Equiv.Perm R) : (permU σ)ᴴ * permU σ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [Equiv.symm_apply_apply, if_true, star_one, one_mul]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg (fun h' => h (by rw [h'])), if_neg h]
      -- y ≠ x so the entry vanishes
  · intro b _ hb
    have : ¬ x = σ.symm b := by
      intro h; apply hb; rw [h]; simp
    simp [this]
  · simp

/-- The pure density matrix of a vector. -/
def pd (φ : R → ℂ) : Matrix R R ℂ := Matrix.of fun x y => φ x * conj (φ y)

lemma permU_pd (σ : Equiv.Perm R) (φ : R → ℂ) :
    permU σ * pd φ * (permU σ)ᴴ = pd (fun x => φ (σ.symm x)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply, pd]
  rw [Finset.sum_eq_single (σ.symm y)]
  · simp only [if_true, star_one, mul_one]
    rw [Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Embedding matrix of an injection. -/
def Jm (ι : R ↪ X) : Matrix R X ℂ := Matrix.of fun r x => if ι r = x then 1 else 0

def Pout (ι : R ↪ X) : Matrix X X ℂ :=
  Matrix.diagonal fun x => if ∃ r, ι r = x then 0 else 1

lemma Pout_herm (ι : R ↪ X) : (Pout ι)ᴴ = Pout ι := by
  unfold Pout; rw [Matrix.diagonal_conjTranspose]; congr 1; funext x
  by_cases h : ∃ r, ι r = x <;> simp [h]

lemma Pout_idem (ι : R ↪ X) : Pout ι * Pout ι = Pout ι := by
  unfold Pout; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext x
  by_cases h : ∃ r, ι r = x <;> simp [h]

lemma Jm_mul_conj (ι : R ↪ X) : Jm ι * (Jm ι)ᴴ = 1 := by
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ι r)]
  · by_cases h : r = r'
    · subst h; simp
    · simp [h, Ne.symm (fun h' => h (ι.injective h'))]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma Pout_conjJ (ι : R ↪ X) : Pout ι * (Jm ι)ᴴ = 0 := by
  ext x r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Pout, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    by_cases h : ι r = x
    · rw [if_pos ⟨r, h⟩]; simp
    · simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma J_Pout (ι : R ↪ X) : Jm ι * Pout ι = 0 := by
  have := congrArg Matrix.conjTranspose (Pout_conjJ ι)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  rw [Pout_herm] at this; exact this

lemma JconjJ_add_Pout (ι : R ↪ X) : (Jm ι)ᴴ * Jm ι + Pout ι = 1 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Pout,
    Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hx : ∃ r, ι r = x
  · obtain ⟨r, hr⟩ := hx
    rw [Finset.sum_eq_single r]
    · subst hr
      by_cases hxy : ι r = y
      · subst hxy; simp
      · simp [hxy]
    · intro b _ hb
      have : ι b ≠ x := by rw [← hr]; exact fun h => hb (ι.injective h)
      simp [this]
    · simp
  · have h0 : ∀ r, ι r ≠ x := fun r h => hx ⟨r, h⟩
    rw [Finset.sum_eq_zero (fun r _ => by simp [h0 r])]
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]

/-- Lift an operator on the registers to the qubit space, identity outside the image. -/
def liftU (ι : R ↪ X) (U : Matrix R R ℂ) : Matrix X X ℂ := (Jm ι)ᴴ * U * Jm ι + Pout ι

lemma liftU_unitary (ι : R ↪ X) (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) :
    (liftU ι U)ᴴ * liftU ι U = 1 := by
  unfold liftU
  have hP : (Pout ι)ᴴ = Pout ι := Pout_herm ι
  have hPP : Pout ι * Pout ι = Pout ι := Pout_idem ι
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have e1 : (Jm ι)ᴴ * (Uᴴ * (Jm ι * ((Jm ι)ᴴ * (U * Jm ι)))) = (Jm ι)ᴴ * Jm ι := by
    rw [← Matrix.mul_assoc (Jm ι), Jm_mul_conj, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul]
  have e2 : (Jm ι)ᴴ * (Uᴴ * (Jm ι * Pout ι)) = 0 := by rw [J_Pout]; simp
  have e3 : Pout ι * ((Jm ι)ᴴ * (U * Jm ι)) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  rw [e1, e2, e3, hPP, add_zero, zero_add]
  exact JconjJ_add_Pout ι

lemma liftU_conj (ι : R ↪ X) (U ρ : Matrix R R ℂ) :
    liftU ι U * ((Jm ι)ᴴ * ρ * Jm ι) * (liftU ι U)ᴴ = (Jm ι)ᴴ * (U * ρ * Uᴴ) * Jm ι := by
  unfold liftU
  have hP : (Pout ι)ᴴ = Pout ι := Pout_herm ι
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have e1 : Jm ι * ((Jm ι)ᴴ * (ρ * (Jm ι * ((Jm ι)ᴴ * (Uᴴ * Jm ι))))) = ρ * (Uᴴ * Jm ι) := by
    rw [← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul,
      ← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul]
  have e2 : Jm ι * ((Jm ι)ᴴ * (ρ * (Jm ι * Pout ι))) = 0 := by rw [J_Pout]; simp
  have e3 : Pout ι * ((Jm ι)ᴴ * (ρ * (Jm ι * ((Jm ι)ᴴ * (Uᴴ * Jm ι))))) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  have e4 : Pout ι * ((Jm ι)ᴴ * (ρ * (Jm ι * Pout ι))) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  rw [e1, e2, e3, e4]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]

end mats

section povm

variable {W' X' : Type} [Fintype W'] [DecidableEq W'] [Fintype X'] [DecidableEq X']

open scoped Kronecker

lemma one_sub_contraction_psd (Tm : Matrix W' W' ℂ)
    (hT : ∀ v : W' → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    (1 - Tmᴴ * Tm).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have h1 : star v ⬝ᵥ v = ((∑ w, Complex.normSq (v w) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have h2 : star (Tm *ᵥ v) ⬝ᵥ (Tm *ᵥ v) = ((∑ c, Complex.normSq ((Tm *ᵥ v) c) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [h1, h2, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith [hT v])

noncomputable def Gd (good : X' → Prop) : Matrix X' X' ℂ :=
  Matrix.diagonal fun x => if good x then 1 else 0

lemma Gd_psd (good : X' → Prop) : (Gd good).PosSemidef := by
  unfold Gd; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

lemma one_sub_Gd_psd (good : X' → Prop) : (1 - Gd good).PosSemidef := by
  have : 1 - Gd good = Matrix.diagonal fun x => if good x then 0 else 1 := by
    unfold Gd; rw [← Matrix.diagonal_one, Matrix.diagonal_sub]; congr 1; funext x
    split_ifs <;> simp
  rw [this]; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

/-- The final POVM on (selected data) × (rest). -/
noncomputable def Mr (Tm : Matrix W' W' ℂ) (good : X' → Prop) :
    Option W' → Matrix (W' × X') (W' × X') ℂ
  | some c => Matrix.vecMulVec (star (Tm c)) (Tm c) ⊗ₖ Gd good
  | none => (1 - Tmᴴ * Tm) ⊗ₖ Gd good + (1 : Matrix W' W' ℂ) ⊗ₖ (1 - Gd good)

lemma Mr_psd (Tm : Matrix W' W' ℂ) (good : X' → Prop)
    (hT : ∀ v : W' → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (o : Option W') : (Mr Tm good o).PosSemidef := by
  cases o with
  | some c => exact (Matrix.posSemidef_vecMulVec_star_self _).kronecker (Gd_psd good)
  | none =>
    exact ((one_sub_contraction_psd Tm hT).kronecker (Gd_psd good)).add
      (Matrix.PosSemidef.one.kronecker (one_sub_Gd_psd good))

lemma Mr_sum (Tm : Matrix W' W' ℂ) (good : X' → Prop) : ∑ o, Mr Tm good o = 1 := by
  rw [Fintype.sum_option]
  ext ⟨w, x⟩ ⟨w', x'⟩
  simp only [Mr, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Prod.mk.injEq]
  have e1 : ∑ c, star (Tm c w) * Tm c w' * Gd good x x' =
      (∑ c, star (Tm c w) * Tm c w') * Gd good x x' := by rw [Finset.sum_mul]
  rw [e1]
  by_cases hw : w = w' <;> by_cases hx : x = x' <;> simp [hw, hx, Complex.star_def] <;> ring

lemma effectProb_lift {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (ι : R ↪ X) (M ρ : Matrix R R ℂ) (c : ℂ) :
    (((Jm ι)ᴴ * M * Jm ι + c • Pout ι) * ((Jm ι)ᴴ * ρ * Jm ι)).trace = (M * ρ).trace := by
  rw [Matrix.add_mul, Matrix.trace_add]
  have h0 : (c • Pout ι * ((Jm ι)ᴴ * ρ * Jm ι)).trace = 0 := by
    rw [Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Pout_conjJ]; simp
  rw [h0, add_zero]
  have : (Jm ι)ᴴ * M * Jm ι * ((Jm ι)ᴴ * ρ * Jm ι) = (Jm ι)ᴴ * (M * ρ) * Jm ι := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Jm_mul_conj, Matrix.one_mul]

/-- The success weight of the outcome `some c` on a pure state of the registers. -/
lemma trace_Mr_pd (Tm : Matrix W' W' ℂ) (good : X' → Prop) (Ψ : W' × X' → ℂ) (c : W') :
    ((Mr Tm good (some c)) * pd Ψ).trace =
      ∑ x, (if good x then ((Complex.normSq (∑ w, Tm c w * Ψ (w, x)) : ℝ) : ℂ) else 0) := by
  unfold Mr pd Gd
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.diagonal_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ∀ w, ∑ p : W' × X', star (Tm c w) * Tm c p.1 * (if x = p.2 then (if good x then 1 else 0) else 0) *
      (Ψ p * conj (Ψ (w, x))) =
      (if good x then star (Tm c w) * conj (Ψ (w, x)) * ∑ w', Tm c w' * Ψ (w', x) else 0) := by
    intro w
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · split_ifs with hg
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w' _ => ?_); simp; ring
      · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [e]
  split_ifs with hg
  · rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [map_mul, Complex.star_def]
  · simp

end povm


section prog

open RandomStreamCI.CodeIntersection

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' NQ : ℕ}

lemma pd_psd {R : Type} [Fintype R] (φ : R → ℂ) : (pd φ).PosSemidef := by
  have : pd φ = Matrix.vecMulVec φ (star φ) := by
    ext x y; simp [pd, Matrix.vecMulVec_apply, Complex.star_def]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star φ

lemma trace_pd {R : Type} [Fintype R] (φ : R → ℂ) :
    (pd φ).trace = ((∑ r, Complex.normSq (φ r) : ℝ) : ℂ) := by
  unfold pd Matrix.trace; push_cast
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Matrix.diag_apply, Matrix.of_apply]
  rw [Complex.mul_conj]

/-- Lift a register operator to the qubits by the embedding. -/
noncomputable def liftR {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (ι : R ↪ X) (ρ : Matrix R R ℂ) : Matrix X X ℂ := (Jm ι)ᴴ * ρ * Jm ι

/-- A one-operator channel. -/
noncomputable def chan {R : Type} [Fintype R] [DecidableEq R] (ι : R ↪ QAlgorithms.Qubits NQ)
    (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) : FiniteChannel NQ where
  count := 1
  kraus := fun _ => liftU ι U
  complete := by
    unfold QAlgorithms.IsKrausFamily
    rw [Fintype.sum_unique]
    convert liftU_unitary ι U hU
  count_bound := Nat.one_le_pow _ _ (by positivity)

lemma chan_apply {R : Type} [Fintype R] [DecidableEq R] (ι : R ↪ QAlgorithms.Qubits NQ)
    (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) (ρ : Matrix R R ℂ) :
    (chan ι U hU).apply (liftR ι ρ) = liftR ι (U * ρ * Uᴴ) := by
  unfold FiniteChannel.apply QAlgorithms.krausApply chan liftR
  simp only
  rw [Fintype.sum_unique]
  convert liftU_conj ι U ρ

/-- The data normalization. -/
noncomputable def c0 (n k' : ℕ) (Al : Type) [Fintype Al] : ℝ :=
  (Real.sqrt (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al))))⁻¹

lemma c0_sq [Nonempty Al] :
    c0 n k' Al ^ 2 * (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) = 1 := by
  unfold c0
  have hpos : (0:ℝ) < Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) := by
    exact_mod_cast Fintype.card_pos
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Initial vector: all data uniform, all ancillas zero. -/
noncomputable def phi0 (n k' : ℕ) (Al : Type) [Fintype Al] [DecidableEq Al] (r : Reg n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((ind (fun _ => false) r : ℝ) : ℂ)

lemma stA_empty_eq (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H ∅ r = ind (fun _ => false) r := by
  unfold stA ind; simp

lemma sum_normSq_c0_ind [Nonempty Al] (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, Complex.normSq (((c0 n k' Al : ℝ) : ℂ) * ((ind H r : ℝ) : ℂ)) = 1 := by
  have e : ∀ r : Reg n k' Al, Complex.normSq (((c0 n k' Al : ℝ) : ℂ) * ((ind H r : ℝ) : ℂ)) =
      c0 n k' Al ^ 2 * ind H r := by
    intro r
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq, ind_sq]
  simp_rw [e]
  rw [← Finset.mul_sum, sum_ind, c0_sq]

lemma initial_valid [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) :
    QAlgorithms.IsDensityMatrix (liftR ι (pd (phi0 n k' Al))) := by
  unfold liftR
  refine ⟨(pd_psd _).conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Jm_mul_conj, Matrix.one_mul, trace_pd]
  unfold phi0
  rw [sum_normSq_c0_ind]; simp

lemma Pout_psd {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] (ι : R ↪ X) :
    (Pout ι).PosSemidef := by
  unfold Pout; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

/-- The measurement on the qubits. -/
noncomputable def meas (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (o : Option (Fin n → Al)) : Matrix (QAlgorithms.Qubits NQ) (QAlgorithms.Qubits NQ) ℂ :=
  (Jm ι)ᴴ * Mr Tm (fun x : RegX n k' Al => goodZ x.2) o * Jm ι +
    (if o = none then (1:ℂ) else 0) • Pout ι

lemma meas_valid (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    QAlgorithms.IsPOVM (meas ι Tm) := by
  refine ⟨fun o => ?_, ?_⟩
  · have h1 := (Mr_psd Tm (fun x : RegX n k' Al => goodZ x.2) hT o).conjTranspose_mul_mul_same (Jm ι)
    unfold meas
    cases o with
    | none => simp only [if_true, one_smul]; exact h1.add (Pout_psd ι)
    | some c => simp only [reduceCtorEq, if_false, zero_smul, add_zero]; exact h1
  · unfold meas
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Mr_sum, Matrix.mul_one,
      ← Finset.sum_smul, Fintype.sum_option]
    simp only [if_true, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, one_smul]
    convert JconjJ_add_Pout ι

/-- The streaming program. -/
noncomputable def prog [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    QuantumProgram n Al where
  q := NQ
  initial := liftR ι (pd (phi0 n k' Al))
  initial_valid := initial_valid ι
  step := fun _ item => chan ι (permU (flipP item.1 item.2)) (permU_unitary _)
  finish := chan ι (permU (selE (n := n) (k' := k') (Al := Al))) (permU_unitary _)
  measurement := meas ι Tm
  measurement_valid := meas_valid ι Tm hT

/-- Addresses read before time `t`. -/
def seenS (π : Order n Al) (t : ℕ) : Finset (Fin n × Al) :=
  Finset.univ.filter (fun u => (π.symm u).val < t)

lemma seenS_zero (π : Order n Al) : seenS π 0 = ∅ := by
  unfold seenS; ext u; simp

lemma seenS_succ (π : Order n Al) (t : ℕ) (h : t < Fintype.card (Address n Al)) :
    seenS π (t + 1) = insert (π ⟨t, h⟩) (seenS π t) := by
  unfold seenS; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h1 | h1
    · exact Or.inr h1
    · left
      have : π.symm u = ⟨t, h⟩ := Fin.ext h1
      rw [← this]; simp
  · rintro (h1 | h1)
    · rw [h1]; simp
    · omega

lemma not_mem_seenS (π : Order n Al) (t : ℕ) (h : t < Fintype.card (Address n Al)) :
    π ⟨t, h⟩ ∉ seenS π t := by
  unfold seenS; simp

lemma seenS_all (π : Order n Al) : seenS π (Fintype.card (Address n Al)) = Finset.univ := by
  unfold seenS; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (π.symm u).isLt

lemma prog_state [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (H : Oracle n Al) (π : Order n Al) (t : ℕ) (ht : t ≤ Fintype.card (Address n Al)) :
    (prog ι Tm hT).state (H, π) t =
      liftR ι (pd (fun r => ((c0 n k' Al : ℝ) : ℂ) * ((stA H (seenS π t) r : ℝ) : ℂ))) := by
  induction t with
  | zero =>
    simp only [QuantumProgram.state, prog]
    have : phi0 n k' Al = fun r => ((c0 n k' Al : ℝ) : ℂ) * ((stA H (seenS π 0) r : ℝ) : ℂ) := by
      funext r; rw [seenS_zero, stA_empty_eq]; rfl
    rw [this]
  | succ t ih =>
    have h : t < Fintype.card (Address n Al) := ht
    simp only [QuantumProgram.state, dif_pos h]
    rw [ih h.le]
    simp only [prog]
    rw [chan_apply, permU_pd]
    congr 2
    funext r
    simp only [streamItem]
    rw [seenS_succ π t h, stA_insert H _ _ (not_mem_seenS π t h)]
    rfl

/-- Final register amplitudes after the selection permutation. -/
noncomputable def PsiF (n k' : ℕ) (Al : Type) [Fintype Al] [DecidableEq Al] (H : Fin n × Al → Bool)
    (r : Reg n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((ind H (selV r) : ℝ) : ℂ)

lemma meas_prob (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (o : Option (Fin n → Al)) (ρ : Matrix (Reg n k' Al) (Reg n k' Al) ℂ) :
    QAlgorithms.effectProb (meas ι Tm o) (liftR ι ρ) =
      ((Mr Tm (fun x : RegX n k' Al => goodZ x.2) o) * ρ).trace.re := by
  unfold QAlgorithms.effectProb meas liftR
  rw [effectProb_lift]

lemma prog_outcome [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (H : Oracle n Al) (π : Order n Al) (o : Option (Fin n → Al)) :
    (prog ι Tm hT).outcomeProbability (H, π) o =
      ((Mr Tm (fun x : RegX n k' Al => goodZ x.2) o) * pd (PsiF n k' Al H)).trace.re := by
  unfold QuantumProgram.outcomeProbability
  rw [prog_state ι Tm hT H π _ le_rfl]
  simp only [prog]
  rw [chan_apply, permU_pd]
  show QAlgorithms.effectProb (meas ι Tm o) (liftR ι _) = _
  rw [meas_prob]
  congr 4
  funext r
  rw [seenS_all, stA_univ]
  rfl

lemma prog_success [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (C : Finset (Fin n → Al)) (π : Order n Al) :
    (prog ι Tm hT).successAtOrder C π =
      (Fintype.card (Oracle n Al) : ℝ)⁻¹ * ∑ H : Oracle n Al, ∑ c : Fin n → Al,
        (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' Al, (if goodZ x.2 then
            Complex.normSq (∑ w, Tm c w * PsiF n k' Al H (w, x)) else 0) else 0) := by
  unfold QuantumProgram.successAtOrder
  congr 1
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  apply Finset.sum_congr (by convert rfl)
  intro H _
  rw [Fintype.sum_option]
  rw [if_neg (show ¬ ValidOutput C H none from fun h => h), zero_add]
  apply Finset.sum_congr (by convert rfl)
  intro c _
  by_cases hc : c ∈ C ∧ ∀ i, H (i, c i) = true
  · rw [if_pos (show ValidOutput C H (some c) from hc), if_pos hc]
    rw [prog_outcome, trace_Mr_pd]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  · rw [if_neg (show ¬ ValidOutput C H (some c) from hc), if_neg hc]

end prog

section anal

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' : ℕ}

noncomputable def tauG (H : Fin n × Al → Bool) (w : Fin n → Al) : ℂ :=
  ∏ i, ((tau1 (fun a => H (i, a)) (w i) : ℝ) : ℂ)

noncomputable def Gx (H : Fin n × Al → Bool) (x : RegX n k' Al) : ℝ :=
  ∏ i, ∏ j' : Fin k', (if x.2 i (swp (x.2 i) j'.succ) = H (i, x.1 i j') then (1:ℝ) else 0)

noncomputable def muX (H : Fin n × Al → Bool) (x : RegX n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((Gx H x : ℝ) : ℂ) *
    ∏ i, ((Real.sqrt ((Finset.univ.filter (fun a => H (i, a) = true)).card : ℝ) : ℝ) : ℂ)

lemma ind_eq_tau1 (h : Al → Bool) (u : Al) :
    (if h u = true then (1:ℝ) else 0) =
      Real.sqrt ((Finset.univ.filter (fun a => h a = true)).card : ℝ) * tau1 h u := by
  unfold tau1
  split_ifs with hu
  · have hpos : (0:ℝ) < Real.sqrt ((Finset.univ.filter (fun a => h a = true)).card : ℝ) := by
      apply Real.sqrt_pos.mpr
      have : 0 < (Finset.univ.filter (fun a => h a = true)).card :=
        Finset.card_pos.mpr ⟨u, by simp [hu]⟩
      exact_mod_cast this
    field_simp
  · simp

lemma PsiF_good (H : Fin n × Al → Bool) (w : Fin n → Al) (x : RegX n k' Al) (hx : goodZ x.2) :
    PsiF n k' Al H (w, x) = muX H x * tauG H w := by
  unfold PsiF muX tauG
  rw [ind_selV_good H (w, x) hx]
  simp only
  have e : (∏ i, (if H (i, w i) = true then (1:ℝ) else 0)) =
      (∏ i, Real.sqrt ((Finset.univ.filter (fun a => H (i, a) = true)).card : ℝ)) *
        ∏ i, tau1 (fun a => H (i, a)) (w i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact ind_eq_tau1 (fun a => H (i, a)) (w i)
  rw [e]
  unfold Gx
  push_cast
  ring

lemma normSq_PsiF (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    Complex.normSq (PsiF n k' Al H r) = c0 n k' Al ^ 2 * ind H (selV r) := by
  unfold PsiF
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq, ind_sq]

lemma total_PsiF [Nonempty Al] (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, Complex.normSq (PsiF n k' Al H r) = 1 := by
  simp_rw [normSq_PsiF]
  rw [← Finset.mul_sum]
  rw [show ∑ r : Reg n k' Al, ind H (selV r) = ∑ r : Reg n k' Al, ind H r from
    Equiv.sum_comp (selE (n := n) (k' := k') (Al := Al)) (fun r => ind H r)]
  rw [sum_ind, c0_sq]

/-- Success weight factorizes over the classical part and the Yamakawa–Zhandry part. -/
lemma success_factor (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ) (C : Finset (Fin n → Al))
    (H : Fin n × Al → Bool) :
    ∑ c : Fin n → Al, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' Al, (if goodZ x.2 then
            Complex.normSq (∑ w, Tm c w * PsiF n k' Al H (w, x)) else 0) else 0) =
      (∑ x : RegX n k' Al, (if goodZ x.2 then Complex.normSq (muX H x) else 0)) *
        ∑ c : Fin n → Al, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          Complex.normSq ((Tm *ᵥ tauG H) c) else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hc
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · have : ∑ w, Tm c w * PsiF n k' Al H (w, x) = muX H x * (Tm *ᵥ tauG H) c := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [PsiF_good H w x hx]; ring
      rw [this, Complex.normSq_mul]
    · simp
  · simp

lemma PG_eq (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, (if goodZ r.2.2 then Complex.normSq (PsiF n k' Al H r) else 0) =
      (∑ x : RegX n k' Al, (if goodZ x.2 then Complex.normSq (muX H x) else 0)) *
        ∑ w, Complex.normSq (tauG H w) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with hx
  · rw [PsiF_good H w x hx, Complex.normSq_mul]
  · simp

lemma nsq_tauG (H : Fin n × Al → Bool) :
    ∑ w, Complex.normSq (tauG H w) =
      ∏ i, (if (Finset.univ.filter (fun a => H (i, a) = true)).Nonempty then (1:ℝ) else 0) := by
  unfold tauG
  simp_rw [map_prod, Complex.normSq_ofReal]
  rw [← Fintype.prod_sum (fun i (u : Al) => tau1 (fun a => H (i, a)) u * tau1 (fun a => H (i, a)) u)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← sum_tau1_sq]
  refine Finset.sum_congr rfl (fun u _ => by ring)

lemma bad_mass_le (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' Al H r)) ≤
      c0 n k' Al ^ 2 * ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) := by
  simp_rw [← bad_coord_mass]
  simp_rw [normSq_PsiF]
  have e1 : ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H (selV r)) =
      ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H r) := by
    exact Equiv.sum_comp (selE (n := n) (k' := k') (Al := Al))
      (fun r => if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H r)
  rw [e1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hg
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => by
      split_ifs <;> simp [ind_nonneg]))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, r.2.2 i j = false := by
      by_contra hc
      apply hg
      intro i
      by_contra hi
      apply hc
      refine ⟨i, fun j => ?_⟩
      by_contra hj
      exact hi ⟨j, by simpa using hj⟩
    calc ind H r = (if ∀ j, r.2.2 i j = false then ind H r else 0) := by rw [if_pos hi]
      _ ≤ ∑ i', (if ∀ j, r.2.2 i' j = false then ind H r else 0) :=
          Finset.single_le_sum (f := fun i' => if ∀ j, r.2.2 i' j = false then ind H r else 0)
            (fun i' _ => by split_ifs <;> simp [ind_nonneg]) (Finset.mem_univ i)

lemma sum_oracle_prodG (G : Fin n → (Al → Bool) → ℝ) :
    ∑ H : Fin n × Al → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) Al Bool) _ _ (fun H => rfl)

/-- Averaged mass of the ancilla patterns with a coordinate without success. -/
lemma avg_bad_le [Nonempty Al] :
    ∑ H : Fin n × Al → Bool, c0 n k' Al ^ 2 * ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) ≤
      (Fintype.card (Fin n × Al → Bool) : ℝ) * n *
        Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card Al)) := by
  set Q : ℝ := (Fintype.card Al : ℝ) with hQd
  have hQ0 : 0 < Q := by rw [hQd]; exact_mod_cast Fintype.card_pos
  set E := Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card Al)) with hE
  set B : ℝ := 2 ^ Fintype.card Al * Q ^ (k' + 1) with hB
  have hB0 : 0 < B := by positivity
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hi : ∀ i : Fin n, ∑ H : Fin n × Al → Bool, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
      ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q) ≤ B ^ n * E := by
    intro i
    have e1 : ∀ H : Fin n × Al → Bool, (∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q)) =
        ∏ i', (if i' = i then
          ((Finset.univ.filter (fun a => H (i', a) = false)).card : ℝ) ^ (k' + 1) else Q ^ (k' + 1)) := by
      intro H
      refine Finset.prod_congr rfl (fun i' _ => ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl (fun H _ => e1 H)]
    have hprod := sum_oracle_prodG (n := n) (Al := Al) (fun i' h => if i' = i then
      ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1) else Q ^ (k' + 1))
    simp only at hprod
    rw [hprod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have e2 : ∏ x ∈ Finset.univ.erase i, ∑ h : Al → Bool,
        (if x = i then ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)
          else Q ^ (k' + 1)) = B ^ (n - 1) := by
      have hx : ∀ x ∈ Finset.univ.erase i, ∑ h : Al → Bool,
          (if x = i then ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)
            else Q ^ (k' + 1)) = B := by
        intro x hx
        rw [Finset.sum_congr rfl (fun h _ => if_neg (Finset.ne_of_mem_erase hx))]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB]
        simp [Fintype.card_fun, Fintype.card_bool]
      rw [Finset.prod_congr rfl hx, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [e2]
    have h1 := avg_miss_le (Al := Al) (k' + 1) Fintype.card_pos
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
    have e3 : B ^ n = B * B ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e3]
    have hBp : 0 ≤ B ^ (n - 1) := by positivity
    calc (∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)) *
          B ^ (n - 1) ≤ (B * E) * B ^ (n - 1) := by
            apply mul_le_mul_of_nonneg_right _ hBp
            rw [hB, hE]; exact h1
      _ = B * B ^ (n - 1) * E := by ring
  calc c0 n k' Al ^ 2 * ∑ i : Fin n, ∑ H : Fin n × Al → Bool, ∏ i', ∏ _j : Fin (k' + 1),
        (if i' = i then ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q)
      ≤ c0 n k' Al ^ 2 * ∑ _i : Fin n, B ^ n * E := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hi i)) (sq_nonneg _)
    _ = (Fintype.card (Fin n × Al → Bool) : ℝ) * n * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc := c0_sq (n := n) (k' := k') (Al := Al)
        have hcard : (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) = Q ^ (n * (k' + 1)) := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_fin]
          push_cast
          rw [← hQd, ← pow_mul, ← pow_add]; congr 1; ring
        have hO : (Fintype.card (Fin n × Al → Bool) : ℝ) = (2 ^ Fintype.card Al) ^ n := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
          push_cast; rw [← pow_mul, mul_comm]
        rw [hcard] at hc
        have hBn : B ^ n = (2 ^ Fintype.card Al) ^ n * Q ^ (n * (k' + 1)) := by
          rw [hB, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k' + 1) n]
        have hc' : c0 n k' Al ^ 2 = (Q ^ (n * (k' + 1)))⁻¹ := by
          have hq : (0:ℝ) < Q ^ (n * (k' + 1)) := by positivity
          field_simp; linarith [hc]
        rw [hO, hBn, hc']
        have hq : (0:ℝ) < Q ^ (n * (k' + 1)) := by positivity
        field_simp

end anal

section mainK

open RandomStreamCI.CodeIntersection

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m k' NQ : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

lemma tauG_eq_tauH (H : Fin n × (Fin m → K) → Bool) : tauG H = tauH H := rfl

lemma nsq_tauG_cases (H : Fin n × (Fin m → K) → Bool) :
    nsq (tauH H) = 1 ∨ nsq (tauH H) = 0 := by
  have h := nsq_tauG (n := n) (Al := Fin m → K) H
  unfold nsq
  rw [← tauG_eq_tauH, h]
  by_cases hall : ∀ i, (Finset.univ.filter (fun a => H (i, a) = true)).Nonempty
  · left; exact Finset.prod_eq_one (fun i _ => by rw [if_pos (hall i)])
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (by rw [Finset.not_nonempty_iff_eq_empty]; exact hi)])

/-- Per-oracle inequality: success dominates the YZ bound minus the selection failure. -/
lemma per_oracle (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (H : Fin n × (Fin m → K) → Bool) :
    (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ -
      ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) ≤
    ∑ c : Fin n → Fin m → K, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then
            Complex.normSq (∑ w, Tmat ψ C Dec c w * PsiF n k' _ H (w, x)) else 0) else 0) := by
  rw [success_factor]
  set SG := ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then Complex.normSq (muX H x) else 0) with hSG
  set PYZ := ∑ c : Fin n → Fin m → K, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
      Complex.normSq ((Tmat ψ C Dec *ᵥ tauG H) c) else 0) with hPYZ
  set bad := ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r))
    with hbad
  set LB := (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ with hLB
  have hSG0 : 0 ≤ SG := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hPYZ0 : 0 ≤ PYZ := Finset.sum_nonneg (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hbad0 : 0 ≤ bad := Finset.sum_nonneg (fun r _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hsplit : (∑ r : Reg n k' (Fin m → K),
      (if goodZ r.2.2 then Complex.normSq (PsiF n k' _ H r) else 0)) + bad = 1 := by
    rw [hbad, ← Finset.sum_add_distrib, ← total_PsiF (n := n) (k' := k') (Al := Fin m → K) H]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs <;> simp
  rw [PG_eq] at hsplit
  have hβ0 : 0 ≤ nsq (bH ψ C Dec H) := nsq_nonneg _
  have hβ'0 : 0 ≤ nsq (psiD C (bH ψ C Dec H)) := nsq_nonneg _
  have hLB1 : LB ≤ 1 := by
    have h1 : (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) ≤ 1 := by
      have : (1 - θ)^2 ≤ 1 := by nlinarith
      have : 0 ≤ (1 - θ)^2 := sq_nonneg _
      nlinarith
    have h2 : 0 ≤ 3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ := by positivity
    rw [hLB]; linarith
  have hPYZ_eq : PYZ = ∑ c, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
      Complex.normSq (Tmap ψ C Dec (tauH H) c) else 0) := by
    rw [hPYZ, Tmat_mulVec, tauG_eq_tauH]
  rcases nsq_tauG_cases H with h1 | h0
  · -- normalized state
    have hNS : ∑ w, Complex.normSq (tauG H w) = 1 := by
      have := h1; unfold nsq at this; rw [← tauG_eq_tauH] at this; exact this
    rw [hNS, mul_one] at hsplit
    have hyz := yz_bound ψ C Dec hψ V hC (tauH H) h1 (fun c => ∀ i, H (i, c i) = true)
      (fun c hc => by
        intro i
        by_contra hi
        apply hc
        unfold tauH
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have : tau1 (fun a => H (i, a)) (c i) = 0 := by
          unfold tau1; rw [if_neg hi]
        rw [this]; simp) θ hθ0 hθ1
    have hb : (fun e => if GoodE C Dec e then 0 else fourier ψ (tauH H) e) = bH ψ C Dec H := rfl
    rw [hb] at hyz
    have hyz' : LB ≤ PYZ := by
      refine le_of_le_of_eq hyz ?_
      rw [hPYZ_eq]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> rfl
    have hP1 : PYZ ≤ 1 := by
      rw [hPYZ_eq]
      calc _ ≤ ∑ c, Complex.normSq (Tmap ψ C Dec (tauH H) c) :=
            Finset.sum_le_sum (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
        _ = nsq (Tmap ψ C Dec (tauH H)) := rfl
        _ ≤ nsq (tauH H) := nsq_Tmap_le ψ C Dec hψ _
        _ = 1 := h1
    have hS1 : SG ≤ 1 := by linarith
    nlinarith
  · have hNS : ∑ w, Complex.normSq (tauG H w) = 0 := by
      have := h0; unfold nsq at this; rw [← tauG_eq_tauH] at this; exact this
    rw [hNS, mul_zero, zero_add] at hsplit
    have : 0 ≤ SG * PYZ := mul_nonneg hSG0 hPYZ0
    linarith

lemma main_bound (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ι : Reg n k' (Fin m → K) ↪ QAlgorithms.Qubits NQ) (π : Order n (Fin m → K)) :
    (1 - θ)^2 * (1 - ∑ e, (if GoodE C Dec e then 0 else noiseWW e)) -
        6 * (∑ e, (if GoodE C Dec e then 0 else noiseWW e)) / θ -
        n * Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card (Fin m → K))) ≤
      (prog ι (Tmat ψ C Dec) (fun v => Tmat_contraction ψ C Dec hψ v)).successAtOrder C π := by
  rw [prog_success]
  set δ := ∑ e, (if GoodE C Dec e then 0 else noiseWW e) with hδ
  set E := Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card (Fin m → K)))
    with hE
  have hOeq : (Fintype.card (Oracle n (Fin m → K)) : ℝ) =
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hOeq]
  set O : ℝ := (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) with hO
  have hO0 : 0 < O := by rw [hO]; exact_mod_cast Fintype.card_pos
  set β := fun H : Fin n × (Fin m → K) → Bool => nsq (bH ψ C Dec H) with hβ
  set β' := fun H : Fin n × (Fin m → K) → Bool => nsq (psiD C (bH ψ C Dec H)) with hβ'
  set bad := fun H : Fin n × (Fin m → K) → Bool => ∑ r : Reg n k' (Fin m → K),
    (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) with hbad
  have hper := fun H => per_oracle (k' := k') ψ C Dec hψ V hC θ hθ0 hθ1 H
  have hsum := Finset.sum_le_sum (fun (H : Fin n × (Fin m → K) → Bool) (_ : H ∈ Finset.univ) =>
    hper H)
  have hlin : ∀ H : Fin n × (Fin m → K) → Bool,
      (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ -
      ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) =
      (1 - θ)^2 - ((1 - θ)^2 + 3 / θ) * β H - (3 / θ) * β' H - bad H := by
    intro H; simp only [hβ, hβ', hbad]; ring
  rw [Finset.sum_congr rfl (fun H _ => hlin H)] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hSβ : ∑ H, β H ≤ O * δ := sum_nsq_bH ψ C Dec hψ hm
  have hSβ' : ∑ H, β' H = ∑ H, β H := sum_nsq_psiD_bH ψ C Dec hψ
  have hSbad : ∑ H, bad H ≤ O * n * E := by
    calc ∑ H, bad H ≤ ∑ H : Fin n × (Fin m → K) → Bool, c0 n k' (Fin m → K) ^ 2 *
          ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
            ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ)
              else (Fintype.card (Fin m → K) : ℝ)) :=
          Finset.sum_le_sum (fun H _ => bad_mass_le H)
      _ ≤ O * n * E := avg_bad_le
  have hβ0 : 0 ≤ ∑ H, β H := Finset.sum_nonneg (fun H _ => nsq_nonneg _)
  have hcoef : 0 ≤ (1 - θ)^2 + 3 / θ := by positivity
  have hfin : O * ((1 - θ)^2 * (1 - δ) - 6 * δ / θ - n * E) ≤
      ∑ H : Fin n × (Fin m → K) → Bool, ∑ c : Fin n → Fin m → K,
        (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then
            Complex.normSq (∑ w, Tmat ψ C Dec c w * PsiF n k' _ H (w, x)) else 0) else 0) := by
    refine le_trans ?_ hsum
    rw [hSβ']
    have h1 : ((1 - θ)^2 + 3 / θ) * ∑ H, β H ≤ ((1 - θ)^2 + 3 / θ) * (O * δ) :=
      mul_le_mul_of_nonneg_left hSβ hcoef
    have h2 : (3 / θ) * ∑ H, β H ≤ (3 / θ) * (O * δ) :=
      mul_le_mul_of_nonneg_left hSβ (by positivity)
    have h3 : O * (6 * δ / θ) = (3 / θ) * (O * δ) + (3 / θ) * (O * δ) := by
      field_simp; ring
    nlinarith
  rw [le_inv_mul_iff₀ hO0]
  convert hfin using 1
  -- the oracle sum in `prog_success` and here agree

end mainK

section final

open RandomStreamCI.CodeIntersection

lemma sum_noiseW {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) : ∑ a : Fin m → K, noiseW a = 1 := by
  unfold noiseW
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.univ.filter (fun a : Fin m → K => a = 0)).card = 1 := by
    rw [Finset.filter_eq' Finset.univ (0 : Fin m → K)]; simp
  have h2 : (Finset.univ.filter (fun a : Fin m → K => ¬ a = 0)).card = Fintype.card (Fin m → K) - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → K)))
      (fun a => a = 0)
    rw [h1, Finset.card_univ] at this; omega
  rw [h1, h2]
  have hQ' : (2:ℝ) ≤ (Fintype.card (Fin m → K) : ℝ) := by exact_mod_cast hQ
  have : ((Fintype.card (Fin m → K) - 1 : ℕ) : ℝ) = (Fintype.card (Fin m → K) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]
  have hpos : (0:ℝ) < (Fintype.card (Fin m → K) : ℝ) - 1 := by linarith
  field_simp
  ring

lemma sum_noiseWW {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) : ∑ e : Fin n → Fin m → K, noiseWW e = 1 := by
  unfold noiseWW
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin m → K) => noiseW a)]
  simp [sum_noiseW hQ]

lemma card_alph_ge_two (q m : ℕ) [Field (FieldLabel q)] (hm : 0 < m) :
    2 ≤ Fintype.card (Fin m → FieldLabel q) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have hq : 2 ≤ Fintype.card (FieldLabel q) := by
    have : Nontrivial (FieldLabel q) := inferInstance
    exact Fintype.one_lt_card
  calc 2 ≤ Fintype.card (FieldLabel q) := hq
    _ = Fintype.card (FieldLabel q) ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card (FieldLabel q) ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Number of qubits used at blocklength `n`. -/
noncomputable def NQf (F : CodeFamily) (n : ℕ) : ℕ :=
  n * (n + 1) * (Nat.log 2 (Fintype.card (F n).Alphabet) + 2)

lemma card_reg_gen {Al : Type} [Fintype Al] (n k' : ℕ) :
    Fintype.card (Reg n k' Al) = (2 * Fintype.card Al) ^ (n * (k' + 1)) := by
  simp only [Reg, RegX, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [mul_pow]
  ring

lemma card_reg_le (F : CodeFamily) (n : ℕ) :
    Fintype.card (Reg n n (F n).Alphabet) ≤ Fintype.card (QAlgorithms.Qubits (NQf F n)) := by
  rw [card_reg_gen]
  set Q := Fintype.card (F n).Alphabet with hQ
  have hq : Fintype.card (QAlgorithms.Qubits (NQf F n)) = 2 ^ (NQf F n) := by
    simp [QAlgorithms.Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hq]
  have h1 : 2 * Q ≤ 2 ^ (Nat.log 2 Q + 2) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
    rw [pow_succ] at this
    rw [pow_succ, pow_succ]
    omega
  calc (2 * Q) ^ (n * (n + 1)) ≤ (2 ^ (Nat.log 2 Q + 2)) ^ (n * (n + 1)) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (NQf F n) := by
        rw [← pow_mul]; unfold NQf; rw [← hQ]; ring_nf

noncomputable def iotaF (F : CodeFamily) (n : ℕ) :
    Reg n n (F n).Alphabet ↪ QAlgorithms.Qubits (NQf F n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (card_reg_le F n))

lemma exists_psi (q : ℕ) [Field (FieldLabel q)] : ∃ ψ : AddChar (FieldLabel q) ℂ, ψ 1 ≠ 1 :=
  AddChar.exists_apply_ne_zero.mpr one_ne_zero

noncomputable def psiF (F : CodeFamily) (n : ℕ) : AddChar (FieldLabel (F n).q) ℂ :=
  Classical.choose (exists_psi (F n).q)

lemma psiF_spec (F : CodeFamily) (n : ℕ) : ∃ a, psiF F n a ≠ 1 :=
  ⟨1, Classical.choose_spec (exists_psi (F n).q)⟩

/-- The program family. -/
noncomputable def progF (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ) :
    QuantumProgram n (F n).Alphabet :=
  prog (iotaF F n) (Tmat (psiF F n) (F n).code (decode n))
    (fun v => Tmat_contraction (psiF F n) (F n).code (decode n) (psiF_spec F n) v)

lemma dual_eq (F : CodeFamily) (n : ℕ) : (F n).dual = dualSet (F n).code := by
  ext x
  rw [mem_dualSet]
  unfold CodeParameters.dual
  rw [Finset.mem_filter]
  simp [dotW]

lemma noiseWeight_eq (F : CodeFamily) (n : ℕ) (e : (F n).Words) :
    (F n).noiseWeight e = noiseWW e := by
  unfold CodeParameters.noiseWeight noiseWW noiseW
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : e i = 0 <;> simp [h]

lemma numeric_final (θ δ E B : ℝ) (n : ℕ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ θ ^ 2) (hE : E ≤ B) :
    1 - (9 * θ + n * B) ≤ (1 - θ)^2 * (1 - δ) - 6 * δ / θ - n * E := by
  have h1 : 1 - 2 * θ - δ ≤ (1 - θ)^2 * (1 - δ) := by
    have hδ1 : δ ≤ 1 := by nlinarith
    nlinarith [sq_nonneg θ, mul_nonneg (sq_nonneg θ) (by linarith : (0:ℝ) ≤ 1 - δ),
      mul_nonneg hθ0.le hδ0]
  have h2 : 6 * δ / θ ≤ 6 * θ := by
    rw [div_le_iff₀ hθ0]; nlinarith
  have h3 : (n : ℝ) * E ≤ n * B := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n)
  have h4 : δ ≤ θ := by nlinarith
  linarith

lemma logb_two_nat_le (n : ℕ) : Real.logb 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc Real.logb 2 n ≤ Real.logb 2 (2 ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) h1
      _ = n := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

lemma natlog_le_logb (Q : ℕ) (hQ : Q ≠ 0) : (Nat.log 2 Q : ℝ) ≤ Real.logb 2 Q := by
  have h1 : (2:ℝ) ^ (Nat.log 2 Q) ≤ Q := by exact_mod_cast Nat.pow_log_le_self 2 hQ
  calc (Nat.log 2 Q : ℝ) = Real.logb 2 ((2:ℝ) ^ (Nat.log 2 Q)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1

lemma memory_bound (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ)
    (hn : 1 ≤ n) (b1 : ℝ) (hb1 : 0 < b1)
    (hhi : log₂ (Fintype.card (F n).Alphabet) ≤ b1 * (n * log₂ n)) :
    ((progF F decode n).memoryBits : ℝ) ≤ (8 * (b1 + 2) + 1) * (n : ℝ) ^ 4 := by
  unfold QuantumProgram.memoryBits
  set Q := Fintype.card (F n).Alphabet with hQ
  have hQ0 : Q ≠ 0 := Fintype.card_ne_zero
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0
  have hq : (progF F decode n).q = NQf F n := rfl
  rw [hq]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : log₂ n ≤ n := logb_two_nat_le n
  have hlogQ : log₂ Q ≤ b1 * (n:ℝ)^2 := by
    calc log₂ Q ≤ b1 * (n * log₂ n) := hhi
      _ ≤ b1 * (n * n) := by
          apply mul_le_mul_of_nonneg_left _ hb1.le
          exact mul_le_mul_of_nonneg_left hlogn (by positivity)
      _ = b1 * (n:ℝ)^2 := by ring
  have hNQ : (NQf F n : ℝ) ≤ 2 * (b1 + 2) * (n:ℝ)^4 := by
    unfold NQf
    push_cast
    have h1 : (Nat.log 2 Q : ℝ) ≤ b1 * (n:ℝ)^2 := le_trans (natlog_le_logb Q hQ0) hlogQ
    have h2 : (n:ℝ) + 1 ≤ 2 * n := by linarith
    have h3 : (Nat.log 2 Q : ℝ) + 2 ≤ (b1 + 2) * (n:ℝ)^2 := by nlinarith
    have h4 : (0:ℝ) ≤ (Nat.log 2 Q : ℝ) + 2 := by positivity
    calc (n:ℝ) * (n + 1) * ((Nat.log 2 Q : ℝ) + 2) ≤ (n:ℝ) * (2 * n) * ((b1 + 2) * (n:ℝ)^2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 h4 (by positivity)
      _ = 2 * (b1 + 2) * (n:ℝ)^4 := by ring
  have hcardO : (Fintype.card (Option (Word n (F n).Alphabet)) : ℝ) = (Q : ℝ) ^ n + 1 := by
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hlogO : log₂ (Fintype.card (Option (Word n (F n).Alphabet))) ≤ 1 + b1 * (n:ℝ)^3 := by
    rw [hcardO]
    have hQn : (1:ℝ) ≤ (Q:ℝ)^n := one_le_pow₀ hQ1
    calc log₂ ((Q:ℝ)^n + 1) ≤ log₂ (2 * (Q:ℝ)^n) := by
          unfold log₂
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + n * log₂ Q := by
          unfold log₂
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            Real.logb_pow]
      _ ≤ 1 + n * (b1 * (n:ℝ)^2) := by
          have := mul_le_mul_of_nonneg_left hlogQ (Nat.cast_nonneg n)
          linarith
      _ = 1 + b1 * (n:ℝ)^3 := by ring
  have hceil : (⌈log₂ (Fintype.card (Option (Word n (F n).Alphabet)))⌉₊ : ℝ) ≤ 2 + b1 * (n:ℝ)^3 := by
    have h0 : 0 ≤ log₂ (Fintype.card (Option (Word n (F n).Alphabet))) := by
      unfold log₂
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast Fintype.card_pos
    have := Nat.ceil_lt_add_one h0
    linarith
  have hn3 : (n:ℝ)^3 ≤ (n:ℝ)^4 := by
    have : (n:ℝ)^4 = (n:ℝ)^3 * n := by ring
    rw [this]; nlinarith [pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3]
  have hn4 : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ hn1
  push_cast
  nlinarith

lemma card_large (Q n : ℕ) (a1 : ℝ) (ha1 : 0 < a1) (hn : 8 / a1 + 4 ≤ n)
    (hlo : a1 * (n * log₂ n) ≤ log₂ Q) (hQ : Q ≠ 0) : ((n:ℝ) + 1)^2 ≤ Q := by
  have hn4 : (4:ℝ) ≤ n := by have : 0 ≤ 8 / a1 := by positivity
                             linarith
  have hn0 : (0:ℝ) < n := by linarith
  have han : 8 ≤ a1 * n := by
    have : 8 / a1 ≤ n := by linarith
    rw [div_le_iff₀ ha1] at this; linarith
  have hl1 : 1 ≤ log₂ n := by
    unfold log₂
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_one]
    linarith
  have hl2 : log₂ ((n:ℝ) + 1) ≤ 1 + log₂ n := by
    unfold log₂
    calc Real.logb 2 ((n:ℝ) + 1) ≤ Real.logb 2 (2 * n) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + Real.logb 2 n := by
          rw [Real.logb_mul (by norm_num) hn0.ne', Real.logb_self_eq_one (by norm_num)]
  have hkey : log₂ (((n:ℝ) + 1)^2) ≤ log₂ Q := by
    have e : log₂ (((n:ℝ) + 1)^2) = 2 * log₂ ((n:ℝ) + 1) := by
      unfold log₂; rw [Real.logb_pow]; push_cast; ring
    rw [e]
    have : 2 * log₂ ((n:ℝ) + 1) ≤ a1 * (n * log₂ n) := by
      have h3 : a1 * (n * log₂ n) = (a1 * n) * log₂ n := by ring
      rw [h3]
      nlinarith
    linarith
  unfold log₂ at hkey
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
  exact (Real.logb_le_logb (by norm_num) (by positivity) hQ0).mp hkey

lemma delta_bound (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ)
    (hm : 0 < (F n).m) (a : ℝ)
    (hδ : 1 - (2 : ℝ)^(-a * n) ≤ eventMass ((F n).noiseWeight)
      (fun e => ∀ x ∈ (F n).dual, decode n (x + e) = x)) :
    ∑ e, (if GoodE (F n).code (decode n) e then 0 else noiseWW e) ≤
      (Real.exp (-(a * Real.log 2 / 2) * n)) ^ 2 := by
  have hsum := sum_noiseWW (n := n) (card_alph_ge_two (F n).q (F n).m hm)
  have hev : eventMass ((F n).noiseWeight) (fun e => ∀ x ∈ (F n).dual, decode n (x + e) = x) =
      ∑ e, (if GoodE (F n).code (decode n) e then noiseWW e else 0) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro e _
    have hiff : (∀ x ∈ (F n).dual, decode n (x + e) = x) ↔ GoodE (F n).code (decode n) e := by
      unfold GoodE; rw [dual_eq]
    by_cases hg : GoodE (F n).code (decode n) e
    · rw [if_pos (hiff.mpr hg), if_pos hg, noiseWeight_eq]
    · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg]
  rw [hev] at hδ
  have hsplit : ∑ e, (if GoodE (F n).code (decode n) e then 0 else noiseWW e) +
      ∑ e, (if GoodE (F n).code (decode n) e then noiseWW e else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have h2 : (2 : ℝ)^(-a * n) = (Real.exp (-(a * Real.log 2 / 2) * n)) ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← h2]
  linarith

lemma eps_tendsto (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ => 9 * Real.exp (-(a * Real.log 2 / 2) * n) +
      n * Real.exp (1 / 8 - ((n:ℝ) + 1) / 2)) Filter.atTop (nhds 0) := by
  have hc : 0 < a * Real.log 2 / 2 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(a * Real.log 2 / 2) * n)) Filter.atTop
      (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => (n:ℝ) * Real.exp (1 / 8 - ((n:ℝ) + 1) / 2)) Filter.atTop
      (nhds 0) := by
    have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hdiv : Filter.Tendsto (fun n : ℕ => (n:ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    have h3 := (hlim.comp hdiv).const_mul (2 * Real.exp (-3 / 8))
    rw [mul_zero] at h3
    refine h3.congr (fun n => ?_)
    simp only [Function.comp, pow_one]
    rw [show (1:ℝ) / 8 - ((n:ℝ) + 1) / 2 = -3 / 8 + -((n:ℝ) / 2) by ring, Real.exp_add]
    ring
  have := (h1.const_mul 9).add h2
  simpa using this

lemma noiseWW_nonneg {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) (e : Fin n → Fin m → K) : 0 ≤ noiseWW e := by
  unfold noiseWW
  apply Finset.prod_nonneg
  intro i _
  unfold noiseW
  have hQ' : (2:ℝ) ≤ (Fintype.card (Fin m → K) : ℝ) := by exact_mod_cast hQ
  split_ifs
  · norm_num
  · have : (0:ℝ) < 2 * ((Fintype.card (Fin m → K) : ℝ) - 1) := by linarith
    positivity

end final

end QUB

namespace DQI

open QUB

section vand

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Few nonzero entries and vanishing power sums force the vector to be zero. -/
lemma vand_zero (α : Fin n ↪ F) (d : ℕ) (v : Fin n → F)
    (hsupp : (Finset.univ.filter (fun i => v i ≠ 0)).card < d)
    (hs : ∀ j : ℕ, j < d → ∑ i, v i * α i ^ j = 0) : v = 0 := by
  by_contra hv
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h; apply hv; funext i; by_contra h'; exact h ⟨i, h'⟩
  set S := (Finset.univ.filter (fun i => v i ≠ 0)).erase i0 with hS
  set p : Polynomial F := ∏ k ∈ S, (Polynomial.X - Polynomial.C (α k)) with hp
  have hdeg : p.natDegree < d := by
    rw [hp, Polynomial.natDegree_finset_prod_X_sub_C_eq_card]
    have : S.card < (Finset.univ.filter (fun i => v i ≠ 0)).card :=
      Finset.card_erase_lt_of_mem (by simp [hi0])
    omega
  have hsum : ∑ i, v i * p.eval (α i) = 0 := by
    have : ∀ i, p.eval (α i) = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * α i ^ j := by
      intro i; rw [Polynomial.eval_eq_sum_range]
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < d := by rw [Finset.mem_range] at hj; omega
    have := hs j hj'
    calc ∑ i, v i * (p.coeff j * α i ^ j) = p.coeff j * ∑ i, v i * α i ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  have hsingle : ∑ i, v i * p.eval (α i) = v i0 * p.eval (α i0) := by
    rw [Finset.sum_eq_single i0]
    · intro i _ hne
      by_cases hvi : v i = 0
      · rw [hvi, zero_mul]
      · have hiS : i ∈ S := by rw [hS]; simp [hvi, hne]
        rw [hp, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero hiS (by simp)]
        ring
    · simp
  have hne : p.eval (α i0) ≠ 0 := by
    rw [hp, Polynomial.eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h
    have hk' : k ≠ i0 := Finset.ne_of_mem_erase hk
    exact hk' (α.injective (sub_eq_zero.mp h).symm)
  rw [hsingle] at hsum
  exact (mul_ne_zero hi0 hne) hsum

end vand

section bmap

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

/-- Generic: a Hermitian idempotent kernel has quadratic form at most the norm. -/
lemma idem_form_le {X : Type} [Fintype X] (K : X → X → ℂ)
    (hherm : ∀ a a', K a a' = conj (K a' a))
    (hidem : ∀ a a'', ∑ a', K a a' * K a' a'' = K a a'') (φ : X → ℂ) :
    (∑ a, ∑ a', conj (φ a) * K a a' * φ a').re ≤ ∑ a, Complex.normSq (φ a) := by
  set ζ : X → ℂ := fun a => ∑ a', K a a' * φ a' with hζ
  have h1 : ∑ a, ∑ a', conj (φ a) * K a a' * φ a' = ∑ a, conj (φ a) * ζ a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hζ]; simp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => by ring)
  have h2 : ∑ a, conj (ζ a) * ζ a = ∑ a, conj (φ a) * ζ a := by
    -- ⟨Kφ, Kφ⟩ = ⟨φ, K² φ⟩ = ⟨φ, K φ⟩
    have e1 : ∀ a, conj (ζ a) = ∑ a', conj (φ a') * K a' a := by
      intro a; rw [hζ]; simp only; rw [map_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [map_mul, ← hherm]; ring
    simp_rw [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [hζ]; simp only
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a'' _ => ?_)
    rw [← hidem a' a'', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have h3 : 0 ≤ ∑ a, Complex.normSq (φ a - ζ a) := Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _)
  have h4 : ∑ a, Complex.normSq (φ a - ζ a) =
      ∑ a, Complex.normSq (φ a) - (∑ a, conj (φ a) * ζ a).re := by
    have e2 : ∀ z w : ℂ, Complex.normSq (z - w) =
        Complex.normSq z - 2 * (conj z * w).re + Complex.normSq w := by
      intro z w
      rw [Complex.normSq_sub]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [e2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e3 : ∑ a, Complex.normSq (ζ a) = (∑ a, conj (φ a) * ζ a).re := by
      rw [← h2, Complex.re_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_comm, Complex.mul_conj]; simp
    rw [e3, ← Finset.mul_sum, ← Complex.re_sum]
    ring
  rw [h1]; linarith

/-- Single-site map: inactive sites go to frequency 0, active ones to nonzero frequencies. -/
noncomputable def bOne (y : F) : Option F → ℂ
  | none => if y = 0 then 1 else 0
  | some v => if y = 0 then 0 else ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ * conj (ψ (v * y))

noncomputable def gOne (w w' : Option F) : ℂ := ∑ y, conj (bOne ψ y w) * bOne ψ y w'

lemma sqrt_card_sq' : ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ =
    ((Fintype.card F : ℝ) : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma psi_mul_conj (z : F) : ψ z * conj (ψ z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]; simp

lemma sum_psi_mul (hψ : ∃ a, ψ a ≠ 1) (c : F) :
    ∑ y : F, ψ (c * y) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, AddChar.map_zero_eq_one]
  · obtain ⟨a, ha⟩ := hψ
    have hshift : ∑ y : F, ψ (c * y) = ψ a * ∑ y : F, ψ (c * y) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight (a / c)) _ _ (fun y => ?_)).symm
      simp only [Equiv.coe_addRight]
      rw [mul_add, mul_div_cancel₀ _ hc, AddChar.map_add_eq_mul]; ring
    have : (1 - ψ a) * ∑ y : F, ψ (c * y) = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm ha
    · exact h

lemma gOne_herm (w w' : Option F) : gOne ψ w w' = conj (gOne ψ w' w) := by
  unfold gOne; rw [map_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul, Complex.conj_conj]; ring

lemma gOne_some (hψ : ∃ a, ψ a ≠ 1) (v v' : F) :
    gOne ψ (some v) (some v') = (if v = v' then 1 else 0) - ((Fintype.card F : ℝ) : ℂ)⁻¹ := by
  unfold gOne bOne
  have e : ∀ y : F, conj (if y = 0 then (0:ℂ) else ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
      conj (ψ (v * y))) * (if y = 0 then 0 else ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
      conj (ψ (v' * y))) = ((Fintype.card F : ℝ) : ℂ)⁻¹ * (ψ ((v - v') * y) - if y = 0 then 1 else 0) := by
    intro y
    split_ifs with hy
    · simp [hy, AddChar.map_zero_eq_one]
    · rw [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
      rw [show ψ ((v - v') * y) = ψ (v * y) * conj (ψ (v' * y)) by
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring]
      rw [← sqrt_card_sq']; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_psi_mul ψ hψ, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have hq : ((Fintype.card F : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    exact_mod_cast this.ne'
  by_cases h : v = v'
  · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
    have : ((Fintype.card F : ℕ) : ℂ) = ((Fintype.card F : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; field_simp
  · rw [if_neg (fun h' => h (sub_eq_zero.mp h')), if_neg h]; ring

lemma gOne_none_none : gOne ψ none none = 1 := by
  unfold gOne bOne
  rw [Finset.sum_eq_single 0]
  · simp
  · intro y _ hy; simp [hy]
  · simp

lemma gOne_none_some (v : F) : gOne ψ none (some v) = 0 := by
  unfold gOne bOne
  apply Finset.sum_eq_zero
  intro y _
  split_ifs <;> simp

lemma gOne_some_none (v : F) : gOne ψ (some v) none = 0 := by
  rw [gOne_herm, gOne_none_some]; simp

lemma gOne_idem (hψ : ∃ a, ψ a ≠ 1) (w w'' : Option F) :
    ∑ w', gOne ψ w w' * gOne ψ w' w'' = gOne ψ w w'' := by
  rw [Fintype.sum_option]
  have hq : ((Fintype.card F : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    exact_mod_cast this.ne'
  have hqc : ((Fintype.card F : ℝ) : ℂ) = ∑ _v : F, (1:ℂ) := by simp
  cases w with
  | none =>
    cases w'' with
    | none => simp [gOne_none_none, gOne_none_some, gOne_some_none]
    | some v'' => simp [gOne_none_none, gOne_none_some, gOne_some_none]
  | some v =>
    cases w'' with
    | none => simp [gOne_none_none, gOne_none_some, gOne_some_none]
    | some v'' =>
      simp only [gOne_some_none, gOne_none_some, zero_mul, zero_add]
      simp_rw [gOne_some ψ hψ]
      have e : ∀ v' : F, ((if v = v' then (1:ℂ) else 0) - ((Fintype.card F : ℝ) : ℂ)⁻¹) *
          ((if v' = v'' then 1 else 0) - ((Fintype.card F : ℝ) : ℂ)⁻¹) =
          (if v = v' then (if v' = v'' then 1 else 0) else 0) -
            ((Fintype.card F : ℝ) : ℂ)⁻¹ * (if v' = v'' then 1 else 0) -
            ((Fintype.card F : ℝ) : ℂ)⁻¹ * (if v = v' then 1 else 0) +
            ((Fintype.card F : ℝ) : ℂ)⁻¹ * ((Fintype.card F : ℝ) : ℂ)⁻¹ := by
        intro v'; split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : ((Fintype.card F : ℕ) : ℂ) = ((Fintype.card F : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      split_ifs <;> field_simp <;> ring

/-- The full product map on all sites. -/
noncomputable def Bfull (φ : (Fin n → Option F) → ℂ) (e : Fin n → F) : ℂ :=
  ∑ a, (∏ i, bOne ψ (e i) (a i)) * φ a

lemma Bfull_contraction (hψ : ∃ a, ψ a ≠ 1) (φ : (Fin n → Option F) → ℂ) :
    ∑ e, Complex.normSq (Bfull ψ φ e) ≤ ∑ a, Complex.normSq (φ a) := by
  have hz : ∀ z : ℂ, Complex.normSq z = (conj z * z).re := by
    intro z; rw [mul_comm, Complex.mul_conj]; simp
  have h1 : ∑ e, Complex.normSq (Bfull ψ φ e) =
      (∑ a, ∑ a', conj (φ a) * (∏ i, gOne ψ (a i) (a' i)) * φ a').re := by
    simp_rw [hz]
    rw [← Complex.re_sum]
    congr 1
    unfold Bfull
    simp_rw [map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    unfold gOne
    rw [Fintype.prod_sum (fun i y => conj (bOne ψ y (a i)) * bOne ψ y (a' i))]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  rw [h1]
  apply idem_form_le
  · intro a a'
    rw [map_prod]
    refine Finset.prod_congr rfl (fun i _ => gOne_herm ψ _ _)
  · intro a a''
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i w => gOne ψ (a i) w * gOne ψ w (a'' i))]
    exact Finset.prod_congr rfl (fun i _ => gOne_idem ψ hψ _ _)

end bmap

section amap

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

def sparseE (ℓ : ℕ) (e : Fin n → F) : Prop := (Finset.univ.filter (fun i => e i ≠ 0)).card ≤ ℓ

def sparseO (ℓ : ℕ) (a : Fin n → Option F) : Prop :=
  (Finset.univ.filter (fun i => a i ≠ none)).card ≤ ℓ

/-- Syndrome of an error vector. -/
def synd (α : Fin n ↪ F) (d : ℕ) (e : Fin n → F) : Fin d → F := fun j => ∑ i, e i * α i ^ (j : ℕ)

lemma eval_coeffPoly {d : ℕ} (x : Fin d → F) (t : F) :
    (QAlgorithms.OPI.coefficientPolynomial x).eval t = ∑ j, x j * t ^ (j : ℕ) := by
  unfold QAlgorithms.OPI.coefficientPolynomial
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.eval_monomial]

lemma pair_synd (α : Fin n ↪ F) (d : ℕ) (e : Fin n → F) (x : Fin d → F) :
    ∑ i, e i * (QAlgorithms.OPI.coefficientPolynomial x).eval (α i) = dot1 (synd α d e) x := by
  unfold dot1 synd
  simp_rw [eval_coeffPoly, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma synd_inj (α : Fin n ↪ F) (d ℓ : ℕ) (hℓ : 2 * ℓ < d) (e e' : Fin n → F)
    (he : sparseE ℓ e) (he' : sparseE ℓ e') (h : synd α d e = synd α d e') : e = e' := by
  have hv := vand_zero α d (e - e') ?_ ?_
  · funext i; have := congrFun hv i; simp only [Pi.sub_apply, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  · have hsub : (Finset.univ.filter (fun i => (e - e') i ≠ 0)) ⊆
        (Finset.univ.filter (fun i => e i ≠ 0)) ∪ (Finset.univ.filter (fun i => e' i ≠ 0)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Finset.mem_union] at hi ⊢
      by_contra hc
      push Not at hc
      apply hi; rw [hc.1, hc.2, sub_zero]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold sparseE at he he'
    omega
  · intro j hj
    have := congrFun h ⟨j, hj⟩
    unfold synd at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [this, sub_self]

/-- Syndrome followed by the inverse Fourier transform, on sparse errors. -/
noncomputable def Amap (α : Fin n ↪ F) (d ℓ : ℕ) (g : (Fin n → F) → ℂ) (x : Fin d → F) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
    ∑ e, (if sparseE ℓ e then g e * chi1 ψ (synd α d e) x else 0)

lemma Amap_iso (hψ : ∃ a, ψ a ≠ 1) (α : Fin n ↪ F) (d ℓ : ℕ) (hℓ : 2 * ℓ < d)
    (g : (Fin n → F) → ℂ) :
    ∑ x, Complex.normSq (Amap ψ α d ℓ g x) =
      ∑ e, (if sparseE ℓ e then Complex.normSq (g e) else 0) := by
  have hz : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := by
    intro z; rw [Complex.mul_conj]; simp
  set G : (Fin n → F) → ℂ := fun e => if sparseE ℓ e then g e else 0 with hG
  have hA : ∀ x, Amap ψ α d ℓ g x = ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
      ∑ e, G e * chi1 ψ (synd α d e) x := by
    intro x; unfold Amap; congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hG]; simp only; split_ifs <;> simp
  simp_rw [hA, hz]
  rw [← Complex.re_sum]
  have hQ : (0:ℝ) < Fintype.card (Fin d → F) := by exact_mod_cast Fintype.card_pos
  have key : ∑ x : Fin d → F, (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
      ∑ e, G e * chi1 ψ (synd α d e) x) *
      conj (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ * ∑ e, G e * chi1 ψ (synd α d e) x) =
      ∑ e, G e * conj (G e) := by
    have e1 : ∀ x : Fin d → F, (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
        ∑ e, G e * chi1 ψ (synd α d e) x) *
        conj (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ * ∑ e, G e * chi1 ψ (synd α d e) x) =
        ((Fintype.card (Fin d → F) : ℝ) : ℂ)⁻¹ * ∑ e, ∑ e', G e * conj (G e') *
          chi1 ψ (synd α d e - synd α d e') x := by
      intro x
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      rw [show ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ * (∑ e, G e * chi1 ψ (synd α d e) x) *
          (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ * ∑ e', conj (G e' * chi1 ψ (synd α d e') x)) =
          (((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹) *
          ((∑ e, G e * chi1 ψ (synd α d e) x) * ∑ e', conj (G e' * chi1 ψ (synd α d e') x)) by ring]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hQ.le, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
      rw [map_mul, ← chi1_sub_left]; ring
    simp_rw [e1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Fin d → F)]
    have e2 : ∀ e e' : Fin n → F, ∑ x : Fin d → F, G e * conj (G e') *
        chi1 ψ (synd α d e - synd α d e') x =
        if e = e' then ((Fintype.card (Fin d → F) : ℝ) : ℂ) * (G e * conj (G e)) else 0 := by
      intro e e'
      rw [← Finset.mul_sum]
      by_cases hee : e = e'
      · subst hee
        simp only [sub_self, chi1_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, if_true]
        push_cast; ring
      · rw [if_neg hee]
        by_cases hGe : G e = 0
        · rw [hGe]; simp
        by_cases hGe' : G e' = 0
        · rw [hGe']; simp
        have hs1 : sparseE ℓ e := by
          by_contra h; apply hGe; rw [hG]; simp [h]
        have hs2 : sparseE ℓ e' := by
          by_contra h; apply hGe'; rw [hG]; simp [h]
        have hne : synd α d e - synd α d e' ≠ 0 := by
          intro h0; exact hee (synd_inj α d ℓ hℓ e e' hs1 hs2 (sub_eq_zero.mp h0))
        rw [sum_chi1 ψ hψ _ hne, mul_zero]
    simp_rw [e2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have : ((Fintype.card (Fin d → F) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  rw [key, Complex.re_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [hG]; simp only
  split_ifs
  · rfl
  · simp

end amap

section tker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

abbrev Rg (n ℓ : ℕ) (F : Type) := {a : Fin n → Option F // sparseO ℓ a}

noncomputable def extR {ℓ : ℕ} (φ : Rg n ℓ F → ℂ) (a : Fin n → Option F) : ℂ :=
  if h : sparseO ℓ a then φ ⟨a, h⟩ else 0

/-- Kernel of the final post-processing map. -/
noncomputable def Tker (α : Fin n ↪ F) (d ℓ : ℕ) : Matrix (Fin d → F) (Rg n ℓ F) ℂ :=
  fun x r => ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
    ∑ e, (if sparseE ℓ e then (∏ i, bOne ψ (e i) (r.1 i)) * chi1 ψ (synd α d e) x else 0)

lemma sum_dite_zero {X M : Type} [Fintype X] [AddCommMonoid M] (P : X → Prop) [DecidablePred P]
    (G : ∀ a, P a → M) :
    ∑ a, (if h : P a then G a h else 0) = ∑ r : Subtype P, G r.1 r.2 := by
  have h1 : ∀ r : Subtype P, G r.1 r.2 = (fun a => if h : P a then G a h else (0:M)) r.1 :=
    fun r => by simp [r.2]
  rw [Finset.sum_congr rfl (fun r _ => h1 r)]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)
    (fun a => if h : P a then G a h else (0:M))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> rfl

lemma sum_extR {ℓ : ℕ} (f : (Fin n → Option F) → ℂ) (φ : Rg n ℓ F → ℂ) :
    ∑ a, f a * extR φ a = ∑ r : Rg n ℓ F, f r.1 * φ r := by
  unfold extR
  have : ∀ a, f a * (if h : sparseO ℓ a then φ ⟨a, h⟩ else 0) =
      if h : sparseO ℓ a then f a * φ ⟨a, h⟩ else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [this]
  exact sum_dite_zero (sparseO ℓ) (fun a h => f a * φ ⟨a, h⟩)

lemma Tker_mulVec (α : Fin n ↪ F) (d ℓ : ℕ) (φ : Rg n ℓ F → ℂ) (x : Fin d → F) :
    (Tker ψ α d ℓ *ᵥ φ) x = Amap ψ α d ℓ (Bfull ψ (extR φ)) x := by
  unfold Amap Bfull Tker
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [sum_extR]
  have e1 : ∀ e : Fin n → F, (if sparseE ℓ e then
      (∑ r : Rg n ℓ F, (∏ i, bOne ψ (e i) (r.1 i)) * φ r) * chi1 ψ (synd α d e) x else 0) =
      ∑ r : Rg n ℓ F, (if sparseE ℓ e then (∏ i, bOne ψ (e i) (r.1 i)) * chi1 ψ (synd α d e) x
        else 0) * φ r := by
    intro e
    split_ifs
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun r _ => by ring)
    · simp
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [mul_assoc, Finset.sum_mul]

lemma Tker_contraction (hψ : ∃ a, ψ a ≠ 1) (α : Fin n ↪ F) (d ℓ : ℕ) (hℓ : 2 * ℓ < d)
    (φ : Rg n ℓ F → ℂ) :
    ∑ x, Complex.normSq ((Tker ψ α d ℓ *ᵥ φ) x) ≤ ∑ r, Complex.normSq (φ r) := by
  simp_rw [Tker_mulVec]
  rw [Amap_iso ψ hψ α d ℓ hℓ]
  calc ∑ e, (if sparseE ℓ e then Complex.normSq (Bfull ψ (extR φ) e) else 0)
      ≤ ∑ e, Complex.normSq (Bfull ψ (extR φ) e) :=
        Finset.sum_le_sum (fun e _ => by split_ifs <;> simp [Complex.normSq_nonneg])
    _ ≤ ∑ a, Complex.normSq (extR φ a) := Bfull_contraction ψ hψ _
    _ = ∑ r, Complex.normSq (φ r) := by
        unfold extR
        have : ∀ a, Complex.normSq (if h : sparseO ℓ a then φ ⟨a, h⟩ else 0) =
            if h : sparseO ℓ a then Complex.normSq (φ ⟨a, h⟩) else 0 := by
          intro a; split_ifs <;> simp
        simp_rw [this]
        exact sum_dite_zero (sparseO ℓ) (fun a h => Complex.normSq (φ ⟨a, h⟩))

end tker

section rectpovm

open scoped Kronecker

lemma one_sub_rect_psd {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Y X ℂ)
    (hA : ∀ v : X → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x)) :
    (1 - Aᴴ * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have h1 : star v ⬝ᵥ v = ((∑ w, Complex.normSq (v w) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have h2 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ((∑ c, Complex.normSq ((A *ᵥ v) c) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [h1, h2, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith [hA v])

/-- POVM from a contraction: outcomes `some y` and a failure outcome. -/
noncomputable def Mrect {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Y X ℂ) :
    Option Y → Matrix X X ℂ
  | some y => Matrix.vecMulVec (star (A y)) (A y)
  | none => 1 - Aᴴ * A

lemma Mrect_psd {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Y X ℂ)
    (hA : ∀ v : X → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x))
    (o : Option Y) : (Mrect A o).PosSemidef := by
  cases o with
  | some y => exact Matrix.posSemidef_vecMulVec_star_self _
  | none => exact one_sub_rect_psd A hA

lemma Mrect_sum {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Y X ℂ) :
    ∑ o, Mrect A o = 1 := by
  rw [Fintype.sum_option]
  simp only [Mrect]
  have : ∑ y, Matrix.vecMulVec (star (A y)) (A y) = Aᴴ * A := by
    ext x x'
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [this]; abel

lemma trace_Mrect_pd {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Y X ℂ)
    (Ψ : X → ℂ) (y : Y) :
    ((Mrect A (some y)) * pd Ψ).trace = ((Complex.normSq ((A *ᵥ Ψ) y) : ℝ) : ℂ) := by
  unfold Mrect pd
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.of_apply]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [map_mul, Complex.star_def]; ring

end rectpovm

section amp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

/-- ±1 phase of the oracle. -/
def hval (H : Fin n × F → Bool) (i : Fin n) (v : F) : ℝ := if H (i, v) = true then 1 else -1

noncomputable def siteAmp (H : Fin n × F → Bool) (i : Fin n) : Option F → ℂ
  | none => 1
  | some v => ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ * (hval H i v : ℂ)

def suppO (a : Fin n → Option F) : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ none)
def suppE (e : Fin n → F) : Finset (Fin n) := Finset.univ.filter (fun i => e i ≠ 0)

/-- The state after the pass. -/
noncomputable def PsiD (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) (r : Rg n ℓ F) : ℂ :=
  (c (suppO r.1).card : ℂ) * ∏ i, siteAmp H i (r.1 i)

noncomputable def hhat (H : Fin n × F → Bool) (i : Fin n) (y : F) : ℂ :=
  ((Fintype.card F : ℝ) : ℂ)⁻¹ * ∑ v, conj (ψ (v * y)) * (hval H i v : ℂ)

noncomputable def muH (H : Fin n × F → Bool) (i : Fin n) : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ v, hval H i v

/-- The DQI amplitude function. -/
noncomputable def Gfun (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) (b : Fin n → F) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ ℓ),
    c I.card * ∏ i ∈ I, (hval H i (b i) - muH H i)

lemma site_sum (H : Fin n × F → Bool) (i : Fin n) (y : F) :
    ∑ w : Option F, bOne ψ y w * siteAmp H i w = if y = 0 then 1 else hhat ψ H i y := by
  rw [Fintype.sum_option]
  unfold bOne siteAmp hhat
  split_ifs with hy
  · simp
  · simp only [zero_mul, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← sqrt_card_sq']; ring

lemma hhat_inv (hψ : ∃ a, ψ a ≠ 1) (H : Fin n × F → Bool) (i : Fin n) (b : F) :
    ∑ y, hhat ψ H i y * ψ (y * b) = (hval H i b : ℂ) := by
  unfold hhat
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ v : F, ∑ y : F, ((Fintype.card F : ℝ) : ℂ)⁻¹ * (conj (ψ (v * y)) * (hval H i v : ℂ)) * ψ (y * b) =
      ((Fintype.card F : ℝ) : ℂ)⁻¹ * (hval H i v : ℂ) * ∑ y : F, ψ ((b - v) * y) := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [show ψ ((b - v) * y) = ψ (y * b) * conj (ψ (v * y)) by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring]
    ring
  simp_rw [e, sum_psi_mul ψ hψ]
  rw [Finset.sum_eq_single b]
  · simp only [sub_self, if_true]
    have : ((Fintype.card F : ℝ) : ℂ) ≠ 0 := by
      have : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
      exact_mod_cast this.ne'
    have h2 : ((Fintype.card F : ℕ) : ℂ) = ((Fintype.card F : ℝ) : ℂ) := by push_cast; rfl
    rw [h2]; field_simp
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv))]; ring
  · simp

lemma hhat_zero (H : Fin n × F → Bool) (i : Fin n) : hhat ψ H i 0 = (muH H i : ℂ) := by
  unfold hhat muH
  simp [AddChar.map_zero_eq_one]

end amp

section ampf

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

lemma prod_bOne_ne (e : Fin n → F) (a : Fin n → Option F) (H : Fin n × F → Bool)
    (h : ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) ≠ 0) :
    suppO a = suppE e := by
  ext i
  simp only [suppO, suppE, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
  cases ha : a i with
  | none =>
    rw [ha] at hi
    simp only [bOne] at hi
    constructor
    · intro h'; exact absurd rfl h'
    · intro he; exfalso; apply hi; simp [he]
  | some v =>
    rw [ha] at hi
    simp only [bOne] at hi
    constructor
    · intro _ he; apply hi; simp [he]
    · intro _; simp

lemma Bfull_Psi (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) (e : Fin n → F) :
    Bfull ψ (extR (PsiD ℓ c H)) e =
      (if sparseE ℓ e then (c (suppE e).card : ℂ) else 0) *
        ∏ i, (if e i = 0 then 1 else hhat ψ H i (e i)) := by
  unfold Bfull
  rw [sum_extR]
  unfold PsiD
  have e1 : ∀ r : Rg n ℓ F, (∏ i, bOne ψ (e i) (r.1 i)) *
      ((c (suppO r.1).card : ℂ) * ∏ i, siteAmp H i (r.1 i)) =
      (fun a : Fin n → Option F => if sparseO ℓ a then (c (suppO a).card : ℂ) *
        ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) else 0) r.1 := by
    intro r
    simp only [r.2, if_true]
    rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl (fun r _ => e1 r)]
  rw [← Finset.sum_subtype (Finset.univ.filter (sparseO ℓ)) (by simp)
    (fun a : Fin n → Option F => if sparseO ℓ a then (c (suppO a).card : ℂ) *
      ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) else 0)]
  rw [Finset.sum_filter]
  have e2 : ∀ a : Fin n → Option F, (if sparseO ℓ a then (if sparseO ℓ a then (c (suppO a).card : ℂ) *
      ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) else 0) else 0) =
      (if sparseE ℓ e then (c (suppE e).card : ℂ) else 0) *
        ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) := by
    intro a
    by_cases hp : ∏ i, (bOne ψ (e i) (a i) * siteAmp H i (a i)) = 0
    · rw [hp]; simp
    · have hs := prod_bOne_ne ψ e a H hp
      have : sparseO ℓ a ↔ sparseE ℓ e := by
        unfold sparseO sparseE
        rw [show (Finset.univ.filter (fun i => a i ≠ none)) = suppO a from rfl, hs]; rfl
      by_cases hse : sparseE ℓ e
      · rw [if_pos (this.mpr hse), if_pos (this.mpr hse), if_pos hse, hs]
      · rw [if_neg (fun h => hse (this.mp h)), if_neg hse]; simp
  simp_rw [e2]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i (w : Option F) => bOne ψ (e i) w * siteAmp H i w)]
  refine Finset.prod_congr rfl (fun i _ => site_sum ψ H i (e i))

lemma sum_by_support (ℓ : ℕ) (c : ℕ → ℝ) (γ : Fin n → F → ℂ) (hγ : ∀ i, γ i 0 = 1) :
    ∑ e : Fin n → F, (if sparseE ℓ e then (c (suppE e).card : ℂ) else 0) * ∏ i, γ i (e i) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ ℓ),
        (c I.card : ℂ) * ∏ i ∈ I, ∑ y ∈ Finset.univ.filter (fun y : F => y ≠ 0), γ i y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun e : Fin n → F => suppE e)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have e1 : ∀ e ∈ Finset.univ.filter (fun e : Fin n → F => suppE e = I),
      (if sparseE ℓ e then (c (suppE e).card : ℂ) else 0) * ∏ i, γ i (e i) =
      (if I.card ≤ ℓ then (c I.card : ℂ) else 0) * ∏ i, γ i (e i) := by
    intro e he
    rw [Finset.mem_filter] at he
    have : sparseE ℓ e ↔ I.card ≤ ℓ := by
      unfold sparseE; rw [show (Finset.univ.filter (fun i => e i ≠ 0)) = suppE e from rfl, he.2]
    by_cases hI : I.card ≤ ℓ
    · rw [if_pos (this.mpr hI), if_pos hI, he.2]
    · rw [if_neg (fun h => hI (this.mp h)), if_neg hI]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  split_ifs with hI
  · congr 1
    rw [Finset.sum_filter]
    have e2 : ∀ e : Fin n → F, (if suppE e = I then ∏ i, γ i (e i) else 0) =
        ∏ i, (if i ∈ I then (if e i ≠ 0 then γ i (e i) else 0) else (if e i = 0 then γ i (e i) else 0)) := by
      intro e
      by_cases hs : suppE e = I
      · rw [if_pos hs]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hmem : i ∈ I ↔ e i ≠ 0 := by rw [← hs]; simp [suppE]
        by_cases hi : i ∈ I
        · rw [if_pos hi, if_pos (hmem.mp hi)]
        · rw [if_neg hi, if_pos (by by_contra h; exact hi (hmem.mpr h))]
      · rw [if_neg hs]
        obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ I ↔ e i ≠ 0) := by
          by_contra hc
          push Not at hc
          apply hs; ext j; simp [suppE, hc j]
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        by_cases hiI : i ∈ I
        · rw [if_pos hiI]
          have : e i = 0 := by by_contra h; exact hi ⟨fun _ => h, fun _ => hiI⟩
          simp [this]
        · rw [if_neg hiI]
          have : e i ≠ 0 := by intro h; exact hi ⟨fun h' => absurd h' hiI, fun h' => absurd h h'⟩
          simp [this]
    simp_rw [e2]
    rw [← Fintype.prod_sum (fun i (y : F) => if i ∈ I then (if y ≠ 0 then γ i y else 0)
      else (if y = 0 then γ i y else 0))]
    rw [← Finset.prod_mul_prod_compl I]
    have e3 : ∏ i ∈ Iᶜ, ∑ y : F, (if i ∈ I then (if y ≠ 0 then γ i y else 0)
        else (if y = 0 then γ i y else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_compl] at hi
      simp only [hi, if_false]
      rw [Finset.sum_ite_eq']; simp [hγ i]
    rw [e3, mul_one]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    simp only [hi, if_true]
    rw [Finset.sum_filter]
  · simp

end ampf

section ampg

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
variable (ψ : AddChar F ℂ)

lemma sum_nonzero_hhat (hψ : ∃ a, ψ a ≠ 1) (H : Fin n × F → Bool) (i : Fin n) (b : F) :
    ∑ y ∈ Finset.univ.filter (fun y : F => y ≠ 0), (if y = 0 then 1 else hhat ψ H i y) * ψ (y * b) =
      ((hval H i b - muH H i : ℝ) : ℂ) := by
  have h1 := hhat_inv ψ hψ H i b
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : F => y ≠ 0)] at h1
  have h2 : ∑ y ∈ Finset.univ.filter (fun y : F => ¬ y ≠ 0), hhat ψ H i y * ψ (y * b) =
      (muH H i : ℂ) := by
    have : Finset.univ.filter (fun y : F => ¬ y ≠ 0) = {0} := by ext y; simp
    rw [this, Finset.sum_singleton, zero_mul, AddChar.map_zero_eq_one, mul_one, hhat_zero]
  rw [h2] at h1
  have h3 : ∑ y ∈ Finset.univ.filter (fun y : F => y ≠ 0), (if y = 0 then 1 else hhat ψ H i y) * ψ (y * b) =
      ∑ y ∈ Finset.univ.filter (fun y : F => y ≠ 0), hhat ψ H i y * ψ (y * b) := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Finset.mem_filter] at hy
    rw [if_neg hy.2]
  rw [h3]
  push_cast
  linear_combination h1

lemma amp_formula (hψ : ∃ a, ψ a ≠ 1) (α : Fin n ↪ F) (d ℓ : ℕ) (c : ℕ → ℝ)
    (H : Fin n × F → Bool) (x : Fin d → F) :
    (Tker ψ α d ℓ *ᵥ PsiD ℓ c H) x = ((Real.sqrt (Fintype.card (Fin d → F)) : ℝ) : ℂ)⁻¹ *
      (Gfun ℓ c H (fun i => (QAlgorithms.OPI.coefficientPolynomial x).eval (α i)) : ℂ) := by
  rw [Tker_mulVec]
  unfold Amap
  congr 1
  set b : Fin n → F := fun i => (QAlgorithms.OPI.coefficientPolynomial x).eval (α i) with hb
  have hchi : ∀ e : Fin n → F, chi1 ψ (synd α d e) x = ∏ i, ψ (e i * b i) := by
    intro e
    unfold chi1
    rw [← pair_synd α d e x, QUB.addChar_sum]
  have e1 : ∀ e : Fin n → F, (if sparseE ℓ e then Bfull ψ (extR (PsiD ℓ c H)) e *
      chi1 ψ (synd α d e) x else 0) =
      (if sparseE ℓ e then (c (suppE e).card : ℂ) else 0) *
        ∏ i, ((if e i = 0 then 1 else hhat ψ H i (e i)) * ψ (e i * b i)) := by
    intro e
    rw [Bfull_Psi, hchi, Finset.prod_mul_distrib]
    split_ifs <;> ring
  simp_rw [e1]
  rw [sum_by_support ℓ c (fun i y => (if y = 0 then 1 else hhat ψ H i y) * ψ (y * b i))
    (fun i => by simp [AddChar.map_zero_eq_one])]
  unfold Gfun
  push_cast
  refine Finset.sum_congr rfl (fun I _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := sum_nonzero_hhat ψ hψ H i (b i)
  rw [this]; push_cast; ring

end ampg

section prob1

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]

/-- ±1 value of a Boolean. -/
def hb (t : Bool) : ℝ := if t = true then 1 else -1

lemma hb_sq (t : Bool) : hb t * hb t = 1 := by unfold hb; split_ifs <;> norm_num

lemma sum_hb (u : F) : ∑ h : F → Bool, hb (h u) = 0 := by
  have h1 : ∑ h : F → Bool, hb (h u) = ∑ h : F → Bool, hb ((QUB.flipE u h) u) :=
    (Equiv.sum_comp (QUB.flipE u) (fun h => hb (h u))).symm
  have h2 : ∀ h : F → Bool, hb ((QUB.flipE u h) u) = - hb (h u) := by
    intro h
    simp only [QUB.flipE, Equiv.coe_fn_mk, Function.update_self]
    unfold hb; cases h u <;> simp
  simp_rw [h2, Finset.sum_neg_distrib] at h1
  linarith

lemma sum_hb_hb (u v : F) :
    ∑ h : F → Bool, hb (h u) * hb (h v) = if u = v then (Fintype.card (F → Bool) : ℝ) else 0 := by
  split_ifs with huv
  · subst huv; simp [hb_sq]
  · have h1 : ∑ h : F → Bool, hb (h u) * hb (h v) =
        ∑ h : F → Bool, hb ((QUB.flipE u h) u) * hb ((QUB.flipE u h) v) :=
      (Equiv.sum_comp (QUB.flipE u) (fun h => hb (h u) * hb (h v))).symm
    have h2 : ∀ h : F → Bool, hb ((QUB.flipE u h) u) * hb ((QUB.flipE u h) v) =
        - (hb (h u) * hb (h v)) := by
      intro h
      simp only [QUB.flipE, Equiv.coe_fn_mk, Function.update_self]
      rw [Function.update_of_ne (Ne.symm huv)]
      unfold hb; cases h u <;> cases h v <;> simp
    simp_rw [h2, Finset.sum_neg_distrib] at h1
    linarith

/-- Mean of the ±1 values of a Boolean function. -/
noncomputable def mh (h : F → Bool) : ℝ := (Fintype.card F : ℝ)⁻¹ * ∑ v, hb (h v)

lemma sum_mh : ∑ h : F → Bool, mh h = 0 := by
  unfold mh; rw [← Finset.mul_sum, Finset.sum_comm]; simp [sum_hb]

lemma sum_hb_mh (u : F) :
    ∑ h : F → Bool, hb (h u) * mh h = (Fintype.card F : ℝ)⁻¹ * (Fintype.card (F → Bool) : ℝ) := by
  unfold mh
  have : ∀ h : F → Bool, hb (h u) * ((Fintype.card F : ℝ)⁻¹ * ∑ v, hb (h v)) =
      (Fintype.card F : ℝ)⁻¹ * ∑ v, hb (h u) * hb (h v) := by
    intro h; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_hb_hb]
  simp

lemma sum_mh_sq :
    ∑ h : F → Bool, mh h * mh h = (Fintype.card F : ℝ)⁻¹ * (Fintype.card (F → Bool) : ℝ) := by
  have : ∀ h : F → Bool, mh h * mh h =
      (Fintype.card F : ℝ)⁻¹ * ∑ u, hb (h u) * mh h := by
    intro h; unfold mh
    rw [mul_assoc, Finset.sum_mul]
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_hb_mh]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp

end prob1

section ortho

variable {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}

lemma ortho (A B : Fin n → (F → Bool) → ℝ) (hA : ∀ i, ∑ h, A i h = 0) (hB : ∀ i, ∑ h, B i h = 0)
    (I J : Finset (Fin n)) :
    ∑ H : Fin n × F → Bool, (∏ i ∈ I, A i (fun v => H (i, v))) * (∏ j ∈ J, B j (fun v => H (j, v))) =
      if I = J then (Fintype.card (F → Bool) : ℝ) ^ (n - I.card) *
        ∏ i ∈ I, ∑ h, A i h * B i h else 0 := by
  have e : ∀ H : Fin n × F → Bool, (∏ i ∈ I, A i (fun v => H (i, v))) *
      (∏ j ∈ J, B j (fun v => H (j, v))) =
      ∏ i, (fun i h => (if i ∈ I then A i h else 1) * (if i ∈ J then B i h else 1)) i
        (fun v => H (i, v)) := by
    intro H
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.univ_inter]
  simp_rw [e]
  have hprod := QUB.sum_oracle_prodG (n := n) (Al := F)
    (fun i h => (if i ∈ I then A i h else 1) * (if i ∈ J then B i h else 1))
  rw [hprod]
  split_ifs with hIJ
  · subst hIJ
    rw [← Finset.prod_mul_prod_compl I]
    have e0 : ∀ i ∈ Iᶜ, ∑ h : F → Bool, (if i ∈ I then A i h else 1) * (if i ∈ I then B i h else 1) =
        (Fintype.card (F → Bool) : ℝ) := by
      intro i hi; rw [Finset.mem_compl] at hi; simp [hi]
    have e1 : ∏ i ∈ Iᶜ, ∑ h : F → Bool, (if i ∈ I then A i h else 1) * (if i ∈ I then B i h else 1) =
        (Fintype.card (F → Bool) : ℝ) ^ (n - I.card) := by
      rw [Finset.prod_congr rfl e0, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [e1, mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    simp only [hi, if_true]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
      by_contra hc
      push Not at hc
      exact hIJ (Finset.ext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hiI : i ∈ I
    · have hiJ : i ∉ J := fun h => hi ⟨fun _ => h, fun _ => hiI⟩
      simp only [hiI, hiJ, if_true, if_false, mul_one]
      exact hA i
    · have hiJ : i ∈ J := by by_contra h; exact hi ⟨fun h' => absurd h' hiI, fun h' => absurd h' h⟩
      simp only [hiI, hiJ, if_true, if_false, one_mul]
      exact hB i

lemma ortho_sum (A B : Fin n → (F → Bool) → ℝ) (hA : ∀ i, ∑ h, A i h = 0) (hB : ∀ i, ∑ h, B i h = 0)
    (T : Finset (Finset (Fin n))) (a b : Finset (Fin n) → ℝ) :
    ∑ H : Fin n × F → Bool, (∑ I ∈ T, a I * ∏ i ∈ I, A i (fun v => H (i, v))) *
      (∑ J ∈ T, b J * ∏ j ∈ J, B j (fun v => H (j, v))) =
      ∑ I ∈ T, a I * b I * ((Fintype.card (F → Bool) : ℝ) ^ (n - I.card) *
        ∏ i ∈ I, ∑ h, A i h * B i h) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I hI => ?_)
  rw [Finset.sum_comm]
  have e : ∀ J ∈ T, ∑ H : Fin n × F → Bool, a I * (∏ i ∈ I, A i (fun v => H (i, v))) *
      (b J * ∏ j ∈ J, B j (fun v => H (j, v))) =
      a I * b J * (if I = J then (Fintype.card (F → Bool) : ℝ) ^ (n - I.card) *
        ∏ i ∈ I, ∑ h, A i h * B i h else 0) := by
    intro J _
    rw [← ortho A B hA hB I J, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun H _ => by ring)
  rw [Finset.sum_congr rfl e]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; rw [if_neg (Ne.symm hJ)]; ring
  · intro h; exact absurd hI h

end ortho

section l2

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {n : ℕ}

noncomputable def N1 (F : Type) [Fintype F] [DecidableEq F] : ℝ := (Fintype.card (F → Bool) : ℝ)

lemma N1_pos : 0 < N1 F := by unfold N1; exact_mod_cast Fintype.card_pos

lemma card_oracle_eq : (Fintype.card (Fin n × F → Bool) : ℝ) = N1 F ^ n := by
  unfold N1
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast; rw [← pow_mul, mul_comm]

lemma ortho_const (A B : Fin n → (F → Bool) → ℝ) (hA : ∀ i, ∑ h, A i h = 0)
    (hB : ∀ i, ∑ h, B i h = 0) (κ : ℝ) (hκ : ∀ i, ∑ h, A i h * B i h = κ * N1 F)
    (T : Finset (Finset (Fin n))) (a b : Finset (Fin n) → ℝ) :
    ∑ H : Fin n × F → Bool, (∑ I ∈ T, a I * ∏ i ∈ I, A i (fun v => H (i, v))) *
      (∑ J ∈ T, b J * ∏ j ∈ J, B j (fun v => H (j, v))) =
      N1 F ^ n * ∑ I ∈ T, a I * b I * κ ^ I.card := by
  rw [ortho_sum A B hA hB, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  simp_rw [hκ]
  rw [Finset.prod_const, mul_pow]
  have hI : I.card ≤ n := by
    calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
      _ = n := by simp
  have : (Fintype.card (F → Bool) : ℝ) ^ (n - I.card) * N1 F ^ I.card = N1 F ^ n := by
    unfold N1; rw [← pow_add]; congr 1; omega
  rw [← this]; ring

lemma sum_fun_bool (f : Bool → ℝ) (u : F) :
    ∑ h : F → Bool, f (h u) = N1 F / 2 * (f true + f false) := by
  have e : ∀ h : F → Bool, f (h u) = f false + (f true - f false) * (if h u = true then 1 else 0) := by
    intro h; cases h u <;> simp
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, QUB.count_true]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold N1
  simp only [Fintype.card_fun, Fintype.card_bool]
  push_cast; ring

variable (b : Fin n → F)

def AX (i : Fin n) (h : F → Bool) : ℝ := hb (h (b i))
noncomputable def AY (i : Fin n) (h : F → Bool) : ℝ := hb (h (b i)) - mh h

lemma sum_AX (i : Fin n) : ∑ h, AX b i h = 0 := sum_hb (b i)
lemma sum_AY (i : Fin n) : ∑ h, AY b i h = 0 := by
  unfold AY; rw [Finset.sum_sub_distrib, sum_hb, sum_mh, sub_zero]

lemma sum_AX_AX (i : Fin n) : ∑ h, AX b i h * AX b i h = 1 * N1 F := by
  unfold AX; rw [sum_hb_hb, if_pos rfl]; unfold N1; ring

lemma sum_AX_AY (i : Fin n) :
    ∑ h, AX b i h * AY b i h = (1 - (Fintype.card F : ℝ)⁻¹) * N1 F := by
  unfold AX AY
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sum_hb_hb, if_pos rfl, sum_hb_mh]; unfold N1; ring

lemma sum_AY_AX (i : Fin n) :
    ∑ h, AY b i h * AX b i h = (1 - (Fintype.card F : ℝ)⁻¹) * N1 F := by
  simp_rw [mul_comm (AY b i _)]; exact sum_AX_AY b i

lemma sum_AY_AY (i : Fin n) :
    ∑ h, AY b i h * AY b i h = (1 - (Fintype.card F : ℝ)⁻¹) * N1 F := by
  unfold AY
  have e : ∀ h : F → Bool, (hb (h (b i)) - mh h) * (hb (h (b i)) - mh h) =
      hb (h (b i)) * hb (h (b i)) - 2 * (hb (h (b i)) * mh h) + mh h * mh h := by
    intro h; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hb_hb, if_pos rfl,
    sum_hb_mh, sum_mh_sq]
  unfold N1; ring

end l2

section l2b

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {n : ℕ}
variable (b : Fin n → F)

def Sset (n ℓ : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => I.card ≤ ℓ)

noncomputable def GfB (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) : ℝ :=
  ∑ I ∈ Sset n ℓ, c I.card * ∏ i ∈ I, AY b i (fun v => H (i, v))

noncomputable def FLB (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) : ℝ :=
  ∑ I ∈ Sset n ℓ, c I.card * ∏ i ∈ I, AX b i (fun v => H (i, v))

noncomputable def FFB (s0 s1 : ℝ) (H : Fin n × F → Bool) : ℝ :=
  ∏ i, (s0 + s1 * AX b i (fun v => H (i, v)))

lemma P3 (ℓ : ℕ) (c : ℕ → ℝ) :
    ∑ H : Fin n × F → Bool, (FLB b ℓ c H - GfB b ℓ c H) ^ 2 =
      N1 F ^ n * ∑ I ∈ Sset n ℓ, c I.card ^ 2 * (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card) := by
  have e : ∀ H : Fin n × F → Bool, (FLB b ℓ c H - GfB b ℓ c H) ^ 2 =
      FLB b ℓ c H * FLB b ℓ c H - FLB b ℓ c H * GfB b ℓ c H - GfB b ℓ c H * FLB b ℓ c H +
        GfB b ℓ c H * GfB b ℓ c H := by intro H; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  unfold FLB GfB
  rw [ortho_const (AX b) (AX b) (sum_AX b) (sum_AX b) 1 (sum_AX_AX b),
    ortho_const (AX b) (AY b) (sum_AX b) (sum_AY b) _ (sum_AX_AY b),
    ortho_const (AY b) (AX b) (sum_AY b) (sum_AX b) _ (sum_AY_AX b),
    ortho_const (AY b) (AY b) (sum_AY b) (sum_AY b) _ (sum_AY_AY b)]
  rw [← mul_sub, ← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [one_pow]; ring

lemma FFB_expand (s0 s1 : ℝ) (H : Fin n × F → Bool) :
    FFB b s0 s1 H = ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      s0 ^ (n - I.card) * s1 ^ I.card * ∏ i ∈ I, AX b i (fun v => H (i, v)) := by
  unfold FFB
  rw [show (∏ i, (s0 + s1 * AX b i (fun v => H (i, v)))) =
      ∏ i, (s1 * AX b i (fun v => H (i, v)) + s0) by
    refine Finset.prod_congr rfl (fun i _ => by ring)]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset
    (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  ring

lemma P2 (s0 s1 : ℝ) (ℓ : ℕ) (c : ℕ → ℝ) :
    ∑ H : Fin n × F → Bool, (FFB b s0 s1 H - FLB b ℓ c H) ^ 2 =
      N1 F ^ n * ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        (s0 ^ (n - I.card) * s1 ^ I.card - (if I.card ≤ ℓ then c I.card else 0)) ^ 2 := by
  have e : ∀ H : Fin n × F → Bool, FFB b s0 s1 H - FLB b ℓ c H =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        (s0 ^ (n - I.card) * s1 ^ I.card - (if I.card ≤ ℓ then c I.card else 0)) *
          ∏ i ∈ I, AX b i (fun v => H (i, v)) := by
    intro H
    rw [FFB_expand]
    unfold FLB Sset
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    split_ifs <;> ring
  simp_rw [e, sq]
  rw [ortho_const (AX b) (AX b) (sum_AX b) (sum_AX b) 1 (sum_AX_AX b)]
  congr 1
  refine Finset.sum_congr rfl (fun I _ => by rw [one_pow]; ring)

lemma P1 (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) :
    ∑ H : Fin n × F → Bool, FFB b s0 s1 H ^ 2 = N1 F ^ n := by
  simp_rw [FFB_expand, sq]
  rw [ortho_const (AX b) (AX b) (sum_AX b) (sum_AX b) 1 (sum_AX_AX b)]
  have : ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      s0 ^ (n - I.card) * s1 ^ I.card * (s0 ^ (n - I.card) * s1 ^ I.card) * 1 ^ I.card = 1 := by
    have h := Finset.sum_pow_mul_eq_add_pow (s1 ^ 2) (s0 ^ 2) (Finset.univ : Finset (Fin n))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, add_comm, hs, one_pow] at h
    refine Eq.trans (Finset.sum_congr rfl (fun I _ => ?_)) h
    rw [one_pow, mul_one, ← pow_mul, ← pow_mul]; ring
  rw [this, mul_one]

end l2b

section cheb

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {n : ℕ}
variable (b : Fin n → F)

def Yv (t : Bool) : ℝ := if t = true then 1 else 0

noncomputable def valB (H : Fin n × F → Bool) : ℝ := ∑ i, Yv (H (i, b i))

lemma sum_prod_bool (u : Fin n → Bool → ℝ) :
    ∑ H : Fin n × F → Bool, ∏ k, u k (H (k, b k)) = ∏ k, (N1 F / 2 * (u k true + u k false)) := by
  have h := QUB.sum_oracle_prodG (n := n) (Al := F) (fun k h => u k (h (b k)))
  rw [h]
  refine Finset.prod_congr rfl (fun k _ => sum_fun_bool (u k) (b k))

lemma cheb_moment (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) :
    ∑ H : Fin n × F → Bool, (valB b H - n * ((s0 + s1) ^ 2 / 2)) ^ 2 * FFB b s0 s1 H ^ 2 =
      N1 F ^ n * (n * ((s0 + s1) ^ 2 / 2 * (1 - (s0 + s1) ^ 2 / 2))) := by
  set p := (s0 + s1) ^ 2 / 2 with hp
  set φ : Bool → ℝ := fun t => (s0 + s1 * hb t) ^ 2 with hφ
  have hφt : φ true = 2 * p := by rw [hφ, hp]; simp [hb]; ring
  have hφf : φ false = 2 * (1 - p) := by
    rw [hφ, hp]; simp [hb]; nlinarith [hs]
  have e1 : ∀ H : Fin n × F → Bool, (valB b H - n * p) ^ 2 * FFB b s0 s1 H ^ 2 =
      ∑ i, ∑ j, ∏ k, (fun k t => φ t * (if k = i then Yv t - p else 1) *
        (if k = j then Yv t - p else 1)) k (H (k, b k)) := by
    intro H
    have hv : valB b H - n * p = ∑ i, (Yv (H (i, b i)) - p) := by
      unfold valB; rw [Finset.sum_sub_distrib]; simp
    rw [hv, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    unfold FFB
    rw [← Finset.prod_pow]
    simp only [hφ]
    unfold AX; ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin n × F → Bool)]
  have e2 : ∀ i j : Fin n, ∑ H : Fin n × F → Bool, ∏ k, (fun k t => φ t * (if k = i then Yv t - p else 1) *
      (if k = j then Yv t - p else 1)) k (H (k, b k)) =
      if i = j then N1 F ^ n * (p * (1 - p)) else 0 := by
    intro i j
    rw [sum_prod_bool b (fun k t => φ t * (if k = i then Yv t - p else 1) *
        (if k = j then Yv t - p else 1))]
    have hk : ∀ k, k ≠ i → k ≠ j → N1 F / 2 * (φ true * (if k = i then Yv true - p else 1) *
        (if k = j then Yv true - p else 1) + φ false * (if k = i then Yv false - p else 1) *
        (if k = j then Yv false - p else 1)) = N1 F := by
      intro k hki hkj
      rw [if_neg hki, if_neg hkj, if_neg hki, if_neg hkj, hφt, hφf]; ring
    split_ifs with hij
    · subst hij
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [Finset.prod_congr rfl (fun k hk' => hk k (Finset.ne_of_mem_erase hk')
        (Finset.ne_of_mem_erase hk'))]
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      simp only [if_true, hφt, hφf, Yv]
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
      have : N1 F ^ n = N1 F * N1 F ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; simp; ring
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_pos rfl, if_neg hij, if_pos rfl, if_neg hij, hφt, hφf]
      simp only [Yv, if_true, Bool.false_eq_true, if_false]
      ring
  simp_rw [e2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end cheb

section comb

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {n : ℕ}
variable (b : Fin n → F)

lemma sq_add_ge (a e θ : ℝ) (hθ : 0 < θ) : (1 - θ) * a ^ 2 - e ^ 2 / θ ≤ (a + e) ^ 2 := by
  have h1 : 0 ≤ (θ * a + e) ^ 2 + θ * e ^ 2 := by positivity
  have h2 : θ * ((a + e) ^ 2) - θ * ((1 - θ) * a ^ 2 - e ^ 2 / θ) = (θ * a + e) ^ 2 + θ * e ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ θ * ((a + e) ^ 2 - ((1 - θ) * a ^ 2 - e ^ 2 / θ)) := by nlinarith
  have := (mul_nonneg_iff_of_pos_left hθ).mp h3
  linarith

lemma low_val_mass (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) (τ : ℝ)
    (hτ : τ < n * ((s0 + s1) ^ 2 / 2)) :
    ∑ H : Fin n × F → Bool, (if valB b H < τ then FFB b s0 s1 H ^ 2 else 0) ≤
      N1 F ^ n * ((n / 4) / (n * ((s0 + s1) ^ 2 / 2) - τ) ^ 2) := by
  set m := n * ((s0 + s1) ^ 2 / 2) with hm
  have hgap : 0 < m - τ := by linarith
  have hpt : ∀ H : Fin n × F → Bool, (if valB b H < τ then FFB b s0 s1 H ^ 2 else 0) ≤
      (valB b H - m) ^ 2 * FFB b s0 s1 H ^ 2 / (m - τ) ^ 2 := by
    intro H
    split_ifs with hv
    · rw [le_div_iff₀ (by positivity)]
      have : (m - τ) ^ 2 ≤ (valB b H - m) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (FFB b s0 s1 H)]
    · positivity
  calc ∑ H : Fin n × F → Bool, (if valB b H < τ then FFB b s0 s1 H ^ 2 else 0)
      ≤ ∑ H : Fin n × F → Bool, (valB b H - m) ^ 2 * FFB b s0 s1 H ^ 2 / (m - τ) ^ 2 :=
        Finset.sum_le_sum (fun H _ => hpt H)
    _ = N1 F ^ n * (n * ((s0 + s1) ^ 2 / 2 * (1 - (s0 + s1) ^ 2 / 2))) / (m - τ) ^ 2 := by
        rw [← Finset.sum_div, cheb_moment b s0 s1 hs]
    _ ≤ N1 F ^ n * ((n / 4) / (m - τ) ^ 2) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (N1_pos.le) n)
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (s0 + s1) ^ 2 / 2 * (1 - (s0 + s1) ^ 2 / 2) ≤ 1 / 4 := by
          nlinarith [sq_nonneg ((s0 + s1) ^ 2 / 2 - 1 / 2)]
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

lemma per_b_bound (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℕ) (c : ℕ → ℝ) (τ : ℝ)
    (hτ : τ < n * ((s0 + s1) ^ 2 / 2)) (D : ℝ) (hD0 : 0 < D)
    (hD : ∑ H : Fin n × F → Bool, (GfB b ℓ c H - FFB b s0 s1 H) ^ 2 ≤ N1 F ^ n * D) :
    N1 F ^ n * (1 - (n / 4) / (n * ((s0 + s1) ^ 2 / 2) - τ) ^ 2 - 2 * Real.sqrt D) ≤
      ∑ H : Fin n × F → Bool, (if τ ≤ valB b H then GfB b ℓ c H ^ 2 else 0) := by
  set θ := Real.sqrt D with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hD0
  have hθsq : θ ^ 2 = D := Real.sq_sqrt hD0.le
  set Pw := (n / 4) / (n * ((s0 + s1) ^ 2 / 2) - τ) ^ 2 with hPw
  have hPw0 : 0 ≤ Pw := by positivity
  have hN : 0 < N1 F ^ n := pow_pos N1_pos n
  have hlow := low_val_mass b s0 s1 hs τ hτ
  have htot := P1 b s0 s1 hs
  -- mass of FF² on the success event
  set A := ∑ H : Fin n × F → Bool, (if τ ≤ valB b H then FFB b s0 s1 H ^ 2 else 0) with hA
  have hAsplit : A + ∑ H : Fin n × F → Bool, (if valB b H < τ then FFB b s0 s1 H ^ 2 else 0) =
      N1 F ^ n := by
    rw [hA, ← Finset.sum_add_distrib, ← htot]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    by_cases h : τ ≤ valB b H
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  have hlow0 : 0 ≤ ∑ H : Fin n × F → Bool, (if valB b H < τ then FFB b s0 s1 H ^ 2 else 0) :=
    Finset.sum_nonneg (fun H _ => by split_ifs <;> positivity)
  have hA1 : N1 F ^ n * (1 - Pw) ≤ A := by nlinarith
  have hA2 : A ≤ N1 F ^ n := by linarith
  -- pointwise
  have hpt : ∀ H : Fin n × F → Bool, (if τ ≤ valB b H then
      (1 - θ) * FFB b s0 s1 H ^ 2 - (GfB b ℓ c H - FFB b s0 s1 H) ^ 2 / θ else
        - ((GfB b ℓ c H - FFB b s0 s1 H) ^ 2 / θ)) ≤
      (if τ ≤ valB b H then GfB b ℓ c H ^ 2 else 0) := by
    intro H
    split_ifs
    · have := sq_add_ge (FFB b s0 s1 H) (GfB b ℓ c H - FFB b s0 s1 H) θ hθ0
      rw [show FFB b s0 s1 H + (GfB b ℓ c H - FFB b s0 s1 H) = GfB b ℓ c H by ring] at this
      exact this
    · have : 0 ≤ (GfB b ℓ c H - FFB b s0 s1 H) ^ 2 / θ := by positivity
      linarith
  have hsum := Finset.sum_le_sum (fun (H : Fin n × F → Bool) (_ : H ∈ Finset.univ) => hpt H)
  have hsplit2 : ∑ H : Fin n × F → Bool, (if τ ≤ valB b H then
      (1 - θ) * FFB b s0 s1 H ^ 2 - (GfB b ℓ c H - FFB b s0 s1 H) ^ 2 / θ else
        - ((GfB b ℓ c H - FFB b s0 s1 H) ^ 2 / θ)) =
      (1 - θ) * A - (∑ H : Fin n × F → Bool, (GfB b ℓ c H - FFB b s0 s1 H) ^ 2) / θ := by
    rw [hA, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    split_ifs <;> ring
  rw [hsplit2] at hsum
  have hB : (∑ H : Fin n × F → Bool, (GfB b ℓ c H - FFB b s0 s1 H) ^ 2) / θ ≤ N1 F ^ n * θ := by
    rw [div_le_iff₀ hθ0]
    calc _ ≤ N1 F ^ n * D := hD
      _ = N1 F ^ n * θ * θ := by rw [← hθsq]; ring
  have hC : N1 F ^ n * (1 - θ - Pw) ≤ (1 - θ) * A := by
    by_cases h1 : 0 ≤ 1 - θ
    · have := mul_le_mul_of_nonneg_left hA1 h1
      nlinarith [mul_nonneg hθ0.le hPw0]
    · push Not at h1
      have := mul_le_mul_of_nonpos_left hA2 h1.le
      nlinarith
  linarith

end comb

section dbound

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {n : ℕ}
variable (b : Fin n → F)

noncomputable def rhoS (n ℓ : ℕ) (s0 s1 : ℝ) : ℝ :=
  ∑ I ∈ Sset n ℓ, (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2

noncomputable def cS (n ℓ : ℕ) (s0 s1 : ℝ) (k : ℕ) : ℝ :=
  s0 ^ (n - k) * s1 ^ k / Real.sqrt (rhoS n ℓ s0 s1)

lemma sum_w_sq (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))), (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2 = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow (s1 ^ 2) (s0 ^ 2) (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, add_comm, hs, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl (fun I _ => ?_)) h
  rw [mul_pow, ← pow_mul, ← pow_mul]; ring

lemma rhoS_le_one (ℓ : ℕ) (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) : rhoS n ℓ s0 s1 ≤ 1 := by
  rw [← sum_w_sq (n := n) s0 s1 hs]
  unfold rhoS Sset
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun I _ _ => sq_nonneg _)

lemma D_bound (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℕ) (hρ : 0 < rhoS n ℓ s0 s1) :
    ∑ H : Fin n × F → Bool, (GfB b ℓ (cS n ℓ s0 s1) H - FFB b s0 s1 H) ^ 2 ≤
      N1 F ^ n * (2 * (ℓ / (Fintype.card F : ℝ)) + 4 * (1 - rhoS n ℓ s0 s1)) := by
  set ρ := rhoS n ℓ s0 s1 with hρd
  set c := cS n ℓ s0 s1 with hc
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hcsq : ∀ k, c k ^ 2 = (s0 ^ (n - k) * s1 ^ k) ^ 2 / ρ := by
    intro k; rw [hc]; unfold cS; rw [div_pow, Real.sq_sqrt hρ.le]
  have hsumc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1 := by
    simp_rw [hcsq]
    rw [← Finset.sum_div]
    exact div_self hρ.ne'
  have hpt : ∀ H : Fin n × F → Bool, (GfB b ℓ c H - FFB b s0 s1 H) ^ 2 ≤
      2 * (FLB b ℓ c H - GfB b ℓ c H) ^ 2 + 2 * (FFB b s0 s1 H - FLB b ℓ c H) ^ 2 := by
    intro H; nlinarith [sq_nonneg (FLB b ℓ c H - GfB b ℓ c H - (FFB b s0 s1 H - FLB b ℓ c H))]
  have h3 := P3 b ℓ c
  have h2 := P2 b s0 s1 ℓ c
  have h3b : ∑ I ∈ Sset n ℓ, c I.card ^ 2 * (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card) ≤
      ℓ / (Fintype.card F : ℝ) := by
    calc ∑ I ∈ Sset n ℓ, c I.card ^ 2 * (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card)
        ≤ ∑ I ∈ Sset n ℓ, c I.card ^ 2 * (ℓ / (Fintype.card F : ℝ)) := by
          apply Finset.sum_le_sum
          intro I hI
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hIl : (I.card : ℝ) ≤ ℓ := by
            unfold Sset at hI; rw [Finset.mem_filter] at hI; exact_mod_cast hI.2
          have hb := one_add_mul_le_pow (a := -(Fintype.card F : ℝ)⁻¹) (by
            have : (Fintype.card F : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
              exact_mod_cast Fintype.card_pos)
            linarith) I.card
          have : 1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card ≤ I.card * (Fintype.card F : ℝ)⁻¹ := by
            rw [← sub_eq_add_neg] at hb
            nlinarith [hb]
          calc 1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card ≤ I.card * (Fintype.card F : ℝ)⁻¹ := this
            _ ≤ ℓ * (Fintype.card F : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hIl (by positivity)
            _ = ℓ / (Fintype.card F : ℝ) := by rw [div_eq_mul_inv]
      _ = ℓ / (Fintype.card F : ℝ) := by rw [← Finset.sum_mul, hsumc, one_mul]
  have h2b : ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      (s0 ^ (n - I.card) * s1 ^ I.card - (if I.card ≤ ℓ then c I.card else 0)) ^ 2 ≤ 2 * (1 - ρ) := by
    have e : ∀ I : Finset (Fin n), (s0 ^ (n - I.card) * s1 ^ I.card -
        (if I.card ≤ ℓ then c I.card else 0)) ^ 2 =
        (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2 -
          (if I.card ≤ ℓ then 2 * (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2 / Real.sqrt ρ -
            (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2 / ρ else 0) := by
      intro I
      split_ifs
      · rw [hc]; unfold cS; rw [← hρd]
        have hs' : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
        have hsp : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
        field_simp
        linear_combination (-((s0 ^ (n - I.card)) ^ 2 * (s1 ^ I.card) ^ 2)) * hs'
      · ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, sum_w_sq s0 s1 hs, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ ℓ) = Sset n ℓ from rfl]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    rw [show ∑ I ∈ Sset n ℓ, (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2 = ρ from rfl]
    have hs' : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
    have hsp : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    have hρ1 : ρ ≤ 1 := rhoS_le_one ℓ s0 s1 hs
    have hsq1 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1
    have : 2 * ρ / Real.sqrt ρ = 2 * Real.sqrt ρ := by
      field_simp; rw [hs']
    rw [this, div_self hρ.ne']
    nlinarith
  calc ∑ H : Fin n × F → Bool, (GfB b ℓ c H - FFB b s0 s1 H) ^ 2
      ≤ ∑ H : Fin n × F → Bool, (2 * (FLB b ℓ c H - GfB b ℓ c H) ^ 2 +
          2 * (FFB b s0 s1 H - FLB b ℓ c H) ^ 2) := Finset.sum_le_sum (fun H _ => hpt H)
    _ = 2 * (N1 F ^ n * ∑ I ∈ Sset n ℓ, c I.card ^ 2 * (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ I.card)) +
        2 * (N1 F ^ n * ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          (s0 ^ (n - I.card) * s1 ^ I.card - (if I.card ≤ ℓ then c I.card else 0)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h2]
    _ ≤ N1 F ^ n * (2 * (ℓ / (Fintype.card F : ℝ)) + 4 * (1 - ρ)) := by
        have hN : 0 < N1 F ^ n := pow_pos N1_pos n
        nlinarith

end dbound

section tail

variable {n : ℕ}

lemma w_sq_eta (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) :
    (Real.sqrt (1 - η) ^ (n - k) * Real.sqrt η ^ k) ^ 2 = (1 - η) ^ (n - k) * η ^ k := by
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - k), mul_comm k, pow_mul, pow_mul,
    Real.sq_sqrt (by linarith), Real.sq_sqrt hη0]

lemma tail_bound (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ℓ : ℕ) :
    1 - rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η) ≤
      Real.exp (-(ℓ + 1 : ℝ) + (Real.exp 1 - 1) * n * η) := by
  have hs : Real.sqrt (1 - η) ^ 2 + Real.sqrt η ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hη0]; ring
  have htot := sum_w_sq (n := n) (Real.sqrt (1 - η)) (Real.sqrt η) hs
  have hsplit : 1 - rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        (if I.card ≤ ℓ then 0 else (1 - η) ^ (n - I.card) * η ^ I.card) := by
    calc 1 - rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η) =
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          (Real.sqrt (1 - η) ^ (n - I.card) * Real.sqrt η ^ I.card) ^ 2) -
          rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η) := by rw [htot]
      _ = _ := by
        unfold rhoS Sset
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [w_sq_eta η hη0 hη1]
        split_ifs <;> ring
  rw [hsplit]
  have hpt : ∀ I : Finset (Fin n), (if I.card ≤ ℓ then 0 else (1 - η) ^ (n - I.card) * η ^ I.card) ≤
      Real.exp (-(ℓ + 1 : ℝ)) * ((Real.exp 1 * η) ^ I.card * (1 - η) ^ (n - I.card)) := by
    intro I
    split_ifs with h
    · have : 0 ≤ 1 - η := by linarith
      positivity
    · push Not at h
      have h1 : (1:ℝ) ≤ Real.exp (-(ℓ + 1 : ℝ)) * Real.exp 1 ^ I.card := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.one_le_exp
        have : ((ℓ:ℝ) + 1) ≤ I.card := by exact_mod_cast h
        linarith
      have h2 : 0 ≤ (1 - η) ^ (n - I.card) * η ^ I.card := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      calc (1 - η) ^ (n - I.card) * η ^ I.card ≤
          (Real.exp (-(ℓ + 1 : ℝ)) * Real.exp 1 ^ I.card) * ((1 - η) ^ (n - I.card) * η ^ I.card) :=
            le_mul_of_one_le_left h2 h1
        _ = Real.exp (-(ℓ + 1 : ℝ)) * ((Real.exp 1 * η) ^ I.card * (1 - η) ^ (n - I.card)) := by
            rw [mul_pow]; ring
  calc ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        (if I.card ≤ ℓ then 0 else (1 - η) ^ (n - I.card) * η ^ I.card)
      ≤ ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          Real.exp (-(ℓ + 1 : ℝ)) * ((Real.exp 1 * η) ^ I.card * (1 - η) ^ (n - I.card)) :=
        Finset.sum_le_sum (fun I _ => hpt I)
    _ = Real.exp (-(ℓ + 1 : ℝ)) * (Real.exp 1 * η + (1 - η)) ^ n := by
        rw [← Finset.mul_sum]
        have := Finset.sum_pow_mul_eq_add_pow (Real.exp 1 * η) (1 - η) (Finset.univ : Finset (Fin n))
        rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
        rw [this]
    _ ≤ Real.exp (-(ℓ + 1 : ℝ)) * Real.exp ((Real.exp 1 - 1) * η) ^ n := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · have := Real.exp_pos 1; nlinarith
        · have := Real.add_one_le_exp ((Real.exp 1 - 1) * η)
          linarith
    _ = Real.exp (-(ℓ + 1 : ℝ) + (Real.exp 1 - 1) * n * η) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

end tail

section dprog

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma diagU_unitary {R : Type} [Fintype R] [DecidableEq R] (s : R → ℝ) (hs : ∀ r, s r * s r = 1) :
    (Matrix.diagonal (fun r => (s r : ℂ)))ᴴ * Matrix.diagonal (fun r => (s r : ℂ)) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext r
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, hs r]; simp

lemma diagU_pd {R : Type} [Fintype R] [DecidableEq R] (s : R → ℝ) (φ : R → ℂ) :
    Matrix.diagonal (fun r => (s r : ℂ)) * pd φ * (Matrix.diagonal (fun r => (s r : ℂ)))ᴴ =
      pd (fun r => (s r : ℂ) * φ r) := by
  ext x y
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [pd, Matrix.of_apply, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

/-- Sign applied by one stream item. -/
def sgnStep (ℓ : ℕ) (u : Fin n × F) (bit : Bool) (r : Rg n ℓ F) : ℝ :=
  if r.1 u.1 = some u.2 then (if bit = true then 1 else -1) else 1

lemma sgnStep_sq (ℓ : ℕ) (u : Fin n × F) (bit : Bool) (r : Rg n ℓ F) :
    sgnStep ℓ u bit r * sgnStep ℓ u bit r = 1 := by
  unfold sgnStep; split_ifs <;> norm_num

noncomputable def phSite (H : Fin n × F → Bool) (A : Finset (Fin n × F)) (i : Fin n) :
    Option F → ℂ
  | none => 1
  | some v => if (i, v) ∈ A then (hval H i v : ℂ) else 1

noncomputable def phA {ℓ : ℕ} (H : Fin n × F → Bool) (A : Finset (Fin n × F)) (r : Rg n ℓ F) : ℂ :=
  ∏ i, phSite H A i (r.1 i)

lemma phA_empty {ℓ : ℕ} (H : Fin n × F → Bool) (r : Rg n ℓ F) : phA H ∅ r = 1 := by
  unfold phA
  apply Finset.prod_eq_one
  intro i _
  cases r.1 i <;> simp [phSite]

lemma phA_insert {ℓ : ℕ} (H : Fin n × F → Bool) (A : Finset (Fin n × F)) (u : Fin n × F)
    (hu : u ∉ A) (r : Rg n ℓ F) :
    phA H (insert u A) r = (sgnStep ℓ u (H u) r : ℂ) * phA H A r := by
  unfold phA sgnStep
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u.1),
    ← Finset.mul_prod_erase _ (fun i => phSite H A i (r.1 i)) (Finset.mem_univ u.1)]
  have hrest : ∏ i ∈ Finset.univ.erase u.1, phSite H (insert u A) i (r.1 i) =
      ∏ i ∈ Finset.univ.erase u.1, phSite H A i (r.1 i) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hne : i ≠ u.1 := Finset.ne_of_mem_erase hi
    cases r.1 i with
    | none => rfl
    | some v =>
      simp only [phSite]
      have : (i, v) ∈ insert u A ↔ (i, v) ∈ A := by
        rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact absurd (congrArg Prod.fst h) hne
          · exact h
        · exact Or.inr
      simp only [this]
  rw [hrest, ← mul_assoc]
  congr 1
  cases hr : r.1 u.1 with
  | none => simp [phSite]
  | some v =>
    by_cases hv : v = u.2
    · subst hv
      simp only [phSite, Prod.mk.eta, Finset.mem_insert_self, if_true, hu, if_false, mul_one]
      rfl
    · have hne : (some v : Option F) ≠ some u.2 := fun h => hv (Option.some_injective _ h)
      simp only [phSite, hne, if_false, one_mul]
      have : (u.1, v) ∈ insert u A ↔ (u.1, v) ∈ A := by
        rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact absurd (congrArg Prod.snd h) hv
          · exact h
        · exact Or.inr
      simp only [this]
      push_cast; ring

noncomputable def site0 : Option F → ℂ
  | none => 1
  | some _ => ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹

noncomputable def phi0D (ℓ : ℕ) (c : ℕ → ℝ) (r : Rg n ℓ F) : ℂ :=
  (c (suppO r.1).card : ℂ) * ∏ i, site0 (r.1 i)

lemma PsiD_eq (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) (r : Rg n ℓ F) :
    PsiD ℓ c H r = phi0D ℓ c r * phA H Finset.univ r := by
  unfold PsiD phi0D phA
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases r.1 i with
  | none => simp [siteAmp, site0, phSite]
  | some v => simp [siteAmp, site0, phSite]

end dprog

section supO

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma sum_by_suppO (ℓ : ℕ) (P : ℕ → ℝ) (γ : Fin n → Option F → ℝ) (hγ : ∀ i, γ i none = 1) :
    ∑ a : Fin n → Option F, (if sparseO ℓ a then P (suppO a).card else 0) * ∏ i, γ i (a i) =
      ∑ I ∈ Sset n ℓ, P I.card * ∏ i ∈ I, ∑ v, γ i (some v) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a : Fin n → Option F => suppO a)]
  unfold Sset
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have e1 : ∀ a ∈ Finset.univ.filter (fun a : Fin n → Option F => suppO a = I),
      (if sparseO ℓ a then P (suppO a).card else 0) * ∏ i, γ i (a i) =
      (if I.card ≤ ℓ then P I.card else 0) * ∏ i, γ i (a i) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have : sparseO ℓ a ↔ I.card ≤ ℓ := by
      unfold sparseO; rw [show (Finset.univ.filter (fun i => a i ≠ none)) = suppO a from rfl, ha.2]
    by_cases hI : I.card ≤ ℓ
    · rw [if_pos (this.mpr hI), if_pos hI, ha.2]
    · rw [if_neg (fun h => hI (this.mp h)), if_neg hI]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  split_ifs with hI
  · congr 1
    rw [Finset.sum_filter]
    have e2 : ∀ a : Fin n → Option F, (if suppO a = I then ∏ i, γ i (a i) else 0) =
        ∏ i, (if i ∈ I then (if a i ≠ none then γ i (a i) else 0)
          else (if a i = none then γ i (a i) else 0)) := by
      intro a
      by_cases hs : suppO a = I
      · rw [if_pos hs]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hmem : i ∈ I ↔ a i ≠ none := by rw [← hs]; simp [suppO]
        by_cases hi : i ∈ I
        · rw [if_pos hi, if_pos (hmem.mp hi)]
        · rw [if_neg hi, if_pos (by by_contra h; exact hi (hmem.mpr h))]
      · rw [if_neg hs]
        obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ I ↔ a i ≠ none) := by
          by_contra hc
          push Not at hc
          apply hs; ext j; simp [suppO, hc j]
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        by_cases hiI : i ∈ I
        · rw [if_pos hiI]
          have : a i = none := by by_contra h; exact hi ⟨fun _ => h, fun _ => hiI⟩
          simp [this]
        · rw [if_neg hiI]
          have : a i ≠ none := by intro h; exact hi ⟨fun h' => absurd h' hiI, fun h' => absurd h h'⟩
          simp [this]
    simp_rw [e2]
    rw [← Fintype.prod_sum (fun i (w : Option F) => if i ∈ I then (if w ≠ none then γ i w else 0)
      else (if w = none then γ i w else 0))]
    rw [← Finset.prod_mul_prod_compl I]
    have e3 : ∏ i ∈ Iᶜ, ∑ w : Option F, (if i ∈ I then (if w ≠ none then γ i w else 0)
        else (if w = none then γ i w else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_compl] at hi
      simp only [hi, if_false]
      rw [Fintype.sum_option]; simp [hγ i]
    rw [e3, mul_one]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    simp only [hi, if_true]
    rw [Fintype.sum_option]; simp
  · simp

lemma sum_Rg {ℓ : ℕ} (f : (Fin n → Option F) → ℝ) :
    ∑ r : Rg n ℓ F, f r.1 = ∑ a : Fin n → Option F, (if sparseO ℓ a then f a else 0) := by
  rw [← Finset.sum_subtype (Finset.univ.filter (sparseO ℓ)) (by simp) f, Finset.sum_filter]

lemma normSq_phi0D (ℓ : ℕ) (c : ℕ → ℝ) :
    ∑ r : Rg n ℓ F, Complex.normSq (phi0D ℓ c r) = ∑ I ∈ Sset n ℓ, c I.card ^ 2 := by
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have e : ∀ r : Rg n ℓ F, Complex.normSq (phi0D ℓ c r) =
      (fun a : Fin n → Option F => c (suppO a).card ^ 2 *
        ∏ i, Complex.normSq (site0 (a i))) r.1 := by
    intro r; unfold phi0D
    rw [Complex.normSq_mul, Complex.normSq_ofReal, map_prod]; ring
  rw [Finset.sum_congr rfl (fun r _ => e r)]
  rw [sum_Rg (ℓ := ℓ) (fun a : Fin n → Option F => c (suppO a).card ^ 2 *
    ∏ i, Complex.normSq (site0 (a i)))]
  have e2 : ∀ a : Fin n → Option F, (if sparseO ℓ a then c (suppO a).card ^ 2 *
      ∏ i, Complex.normSq (site0 (a i)) else 0) =
      (if sparseO ℓ a then c (suppO a).card ^ 2 else 0) * ∏ i, Complex.normSq (site0 (a i)) := by
    intro a; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun a _ => e2 a)]
  rw [sum_by_suppO ℓ (fun k => c k ^ 2) (fun i w => Complex.normSq (site0 w))
    (fun i => by simp [site0])]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have : ∀ i ∈ I, ∑ v : F, Complex.normSq (site0 (some v)) = 1 := by
    intro i _
    simp only [site0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hq.le]
    field_simp
  rw [Finset.prod_congr rfl this, Finset.prod_const_one, mul_one]

lemma card_Rg (ℓ : ℕ) :
    (Fintype.card (Rg n ℓ F) : ℝ) = ∑ I ∈ Sset n ℓ, (Fintype.card F : ℝ) ^ I.card := by
  have h1 : (Fintype.card (Rg n ℓ F) : ℝ) = ∑ r : Rg n ℓ F, (fun _ : Fin n → Option F => (1:ℝ)) r.1 := by
    simp
  rw [h1, sum_Rg (ℓ := ℓ) (fun _ : Fin n → Option F => (1:ℝ))]
  have e2 : ∀ a : Fin n → Option F, (if sparseO ℓ a then (1:ℝ) else 0) =
      (if sparseO ℓ a then (fun _ : ℕ => (1:ℝ)) (suppO a).card else 0) * ∏ i : Fin n, (fun _ _ => (1:ℝ)) i (a i) := by
    intro a; simp
  rw [Finset.sum_congr rfl (fun a _ => e2 a)]
  rw [sum_by_suppO ℓ (fun _ => (1:ℝ)) (fun _ _ => (1:ℝ)) (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  simp

end supO

section dprog2

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n NQ : ℕ}

noncomputable def measD {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ)
    (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ) (o : Option (Fin d → F)) :
    Matrix (QAlgorithms.Qubits NQ) (QAlgorithms.Qubits NQ) ℂ :=
  (Jm ι)ᴴ * Mrect A o * Jm ι + (if o = none then (1:ℂ) else 0) • Pout ι

lemma measD_valid {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ)
    (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ)
    (hA : ∀ v : Rg n ℓ F → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x)) :
    QAlgorithms.IsPOVM (measD ι A) := by
  refine ⟨fun o => ?_, ?_⟩
  · have h1 := (Mrect_psd A hA o).conjTranspose_mul_mul_same (Jm ι)
    unfold measD
    cases o with
    | none => simp only [if_true, one_smul]; exact h1.add (Pout_psd ι)
    | some c => simp only [reduceCtorEq, if_false, zero_smul, add_zero]; exact h1
  · unfold measD
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Mrect_sum, Matrix.mul_one,
      ← Finset.sum_smul, Fintype.sum_option]
    simp only [if_true, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, one_smul]
    convert JconjJ_add_Pout ι

lemma measD_prob {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ)
    (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ) (o : Option (Fin d → F))
    (ρ : Matrix (Rg n ℓ F) (Rg n ℓ F) ℂ) :
    QAlgorithms.effectProb (measD ι A o) (liftR ι ρ) = ((Mrect A o) * ρ).trace.re := by
  unfold QAlgorithms.effectProb measD liftR
  rw [effectProb_lift]

lemma initialD_valid {ℓ : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ) (c : ℕ → ℝ)
    (hc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1) :
    QAlgorithms.IsDensityMatrix (liftR ι (pd (phi0D ℓ c))) := by
  unfold liftR
  refine ⟨(pd_psd _).conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Jm_mul_conj, Matrix.one_mul, trace_pd,
    normSq_phi0D, hc]
  simp

/-- The DQI streaming program. -/
noncomputable def progD {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ) (c : ℕ → ℝ)
    (hc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1) (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ)
    (hA : ∀ v : Rg n ℓ F → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x)) :
    PolynomialProgram n d F where
  q := NQ
  initial := liftR ι (pd (phi0D ℓ c))
  initial_valid := initialD_valid ι c hc
  step := fun _ item => chan ι (Matrix.diagonal (fun r => (sgnStep ℓ item.1 item.2 r : ℂ)))
    (diagU_unitary _ (sgnStep_sq ℓ item.1 item.2))
  finish := chan ι (1 : Matrix (Rg n ℓ F) (Rg n ℓ F) ℂ) (by simp)
  measurement := measD ι A
  measurement_valid := measD_valid ι A hA

lemma progD_state {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ) (c : ℕ → ℝ)
    (hc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1) (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ)
    (hA : ∀ v : Rg n ℓ F → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x))
    (H : Oracle n F) (π : Order n F) (t : ℕ) (ht : t ≤ Fintype.card (Address n F)) :
    (progD ι c hc A hA).state (H, π) t =
      liftR ι (pd (fun r => phi0D ℓ c r * phA H (QUB.seenS π t) r)) := by
  induction t with
  | zero =>
    simp only [PolynomialProgram.state, progD]
    congr 2
    funext r
    rw [QUB.seenS_zero, phA_empty, mul_one]
  | succ t ih =>
    have h : t < Fintype.card (Address n F) := ht
    simp only [PolynomialProgram.state, dif_pos h]
    rw [ih h.le]
    simp only [progD]
    rw [chan_apply, diagU_pd]
    congr 2
    funext r
    simp only [streamItem]
    rw [QUB.seenS_succ π t h, phA_insert H _ _ (QUB.not_mem_seenS π t h)]
    ring

lemma progD_outcome {ℓ d : ℕ} (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ) (c : ℕ → ℝ)
    (hc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1) (A : Matrix (Fin d → F) (Rg n ℓ F) ℂ)
    (hA : ∀ v : Rg n ℓ F → ℂ, ∑ y, Complex.normSq ((A *ᵥ v) y) ≤ ∑ x, Complex.normSq (v x))
    (H : Oracle n F) (π : Order n F) (o : Option (Fin d → F)) :
    (progD ι c hc A hA).outcomeProbability (H, π) o =
      ((Mrect A o) * pd (PsiD ℓ c H)).trace.re := by
  unfold PolynomialProgram.outcomeProbability
  rw [progD_state ι c hc A hA H π _ le_rfl]
  simp only [progD]
  rw [chan_apply]
  show QAlgorithms.effectProb (measD ι A o) (liftR ι _) = _
  rw [measD_prob]
  congr 4
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  congr 1
  funext r
  rw [QUB.seenS_all, PsiD_eq]

end dprog2

section dsucc

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n NQ : ℕ}
variable (ψ : AddChar F ℂ)

lemma value_eq (H : Fin n × F → Bool) (w : Fin n → F) :
    ((value H w Finset.univ : ℕ) : ℝ) = valB w H := by
  unfold value valB wordAddresses
  rw [Finset.inter_univ, Finset.filter_map, Finset.card_map, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Yv, Function.comp]
  rfl

lemma GfB_eq (ℓ : ℕ) (c : ℕ → ℝ) (H : Fin n × F → Bool) (b : Fin n → F) :
    GfB b ℓ c H = Gfun ℓ c H b := rfl

lemma progD_success (hψ : ∃ a, ψ a ≠ 1) (α : Fin n ↪ F) (d ℓ : ℕ) (hℓ : 2 * ℓ < d)
    (ι : Rg n ℓ F ↪ QAlgorithms.Qubits NQ) (s0 s1 : ℝ) (hs : s0 ^ 2 + s1 ^ 2 = 1)
    (hc : ∑ I ∈ Sset n ℓ, cS n ℓ s0 s1 I.card ^ 2 = 1)
    (τ : ℕ) (hτ : (τ : ℝ) < n * ((s0 + s1) ^ 2 / 2)) (D : ℝ) (hD0 : 0 < D)
    (hD : ∀ b : Fin n → F, ∑ H : Fin n × F → Bool,
      (GfB b ℓ (cS n ℓ s0 s1) H - FFB b s0 s1 H) ^ 2 ≤ N1 F ^ n * D)
    (π : Order n F) :
    1 - (n / 4) / (n * ((s0 + s1) ^ 2 / 2) - τ) ^ 2 - 2 * Real.sqrt D ≤
      (progD ι (cS n ℓ s0 s1) hc (Tker ψ α d ℓ)
        (fun v => Tker_contraction ψ hψ α d ℓ hℓ v)).successAtOrder α τ π := by
  set Pw := (n / 4) / (n * ((s0 + s1) ^ 2 / 2) - τ) ^ 2 with hPw
  unfold PolynomialProgram.successAtOrder
  have hO : (Fintype.card (Oracle n F) : ℝ) = N1 F ^ n := by
    rw [← card_oracle_eq]
  rw [hO]
  have hN : 0 < N1 F ^ n := pow_pos N1_pos n
  have hqd : (0:ℝ) < Fintype.card (Fin d → F) := by exact_mod_cast Fintype.card_pos
  -- rewrite the inner sum
  have e1 : ∀ H : Oracle n F, (∑ out : Option (Fin d → F),
      if PolynomialProgram.ValidPolynomial α τ H out then
        (progD ι (cS n ℓ s0 s1) hc (Tker ψ α d ℓ) (fun v => Tker_contraction ψ hψ α d ℓ hℓ v)).outcomeProbability
          (H, π) out else 0) =
      ∑ x : Fin d → F, (if (τ : ℝ) ≤ valB (evaluation α x) H then
        (Fintype.card (Fin d → F) : ℝ)⁻¹ * GfB (evaluation α x) ℓ (cS n ℓ s0 s1) H ^ 2 else 0) := by
    intro H
    rw [Fintype.sum_option]
    rw [if_neg (show ¬ PolynomialProgram.ValidPolynomial α τ H none from fun h => h), zero_add]
    apply Finset.sum_congr (by convert rfl)
    intro x _
    have hval : PolynomialProgram.ValidPolynomial α τ H (some x) ↔ (τ : ℝ) ≤ valB (evaluation α x) H := by
      show τ ≤ value H (evaluation α x) Finset.univ ↔ _
      rw [← value_eq]; exact_mod_cast Iff.rfl
    by_cases hv : (τ : ℝ) ≤ valB (evaluation α x) H
    · rw [if_pos (hval.mpr hv), if_pos hv, progD_outcome, trace_Mrect_pd, amp_formula ψ hψ]
      simp only [Complex.ofReal_re]
      rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
        Real.mul_self_sqrt hqd.le, Complex.normSq_ofReal, GfB_eq]
      have : (fun i => (QAlgorithms.OPI.coefficientPolynomial x).eval (α i)) = evaluation α x := rfl
      rw [this]; ring
    · rw [if_neg (fun h => hv (hval.mp h)), if_neg hv]
  rw [Finset.sum_congr rfl (fun H _ => e1 H)]
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin d → F, (Fintype.card (Fin d → F) : ℝ)⁻¹ * (N1 F ^ n * (1 - Pw - 2 * Real.sqrt D)) ≤
      ∑ H : Oracle n F, (if (τ : ℝ) ≤ valB (evaluation α x) H then
        (Fintype.card (Fin d → F) : ℝ)⁻¹ * GfB (evaluation α x) ℓ (cS n ℓ s0 s1) H ^ 2 else 0) := by
    intro x
    have hb := per_b_bound (evaluation α x) s0 s1 hs ℓ (cS n ℓ s0 s1) τ hτ D hD0 (hD (evaluation α x))
    have e2 : ∑ H : Oracle n F, (if (τ : ℝ) ≤ valB (evaluation α x) H then
        (Fintype.card (Fin d → F) : ℝ)⁻¹ * GfB (evaluation α x) ℓ (cS n ℓ s0 s1) H ^ 2 else 0) =
        (Fintype.card (Fin d → F) : ℝ)⁻¹ * ∑ H : Fin n × F → Bool,
          (if (τ : ℝ) ≤ valB (evaluation α x) H then GfB (evaluation α x) ℓ (cS n ℓ s0 s1) H ^ 2 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr (by convert rfl)
      intro H _
      split_ifs <;> ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum := Finset.sum_le_sum (fun (x : Fin d → F) (_ : x ∈ Finset.univ) => hx x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [le_inv_mul_iff₀ hN]
  have : (Fintype.card (Fin d → F) : ℝ) * ((Fintype.card (Fin d → F) : ℝ)⁻¹ *
      (N1 F ^ n * (1 - Pw - 2 * Real.sqrt D))) = N1 F ^ n * (1 - Pw - 2 * Real.sqrt D) := by
    field_simp
  rw [this] at hsum
  linarith

end dsucc

section dmem

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma card_Sset_le (ℓ : ℕ) (hn : 1 ≤ n) : ((Sset n ℓ).card : ℝ) ≤ (ℓ + 1) * (n : ℝ) ^ ℓ := by
  have h1 : ((Sset n ℓ).card : ℝ) = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      (fun k : ℕ => if k ≤ ℓ then (1:ℝ) else 0) I.card := by
    unfold Sset
    rw [Finset.powerset_univ, Finset.card_filter]; push_cast; rfl
  have h2 := Finset.sum_powerset_apply_card (fun k : ℕ => if k ≤ ℓ then (1:ℝ) else 0)
    (x := (Finset.univ : Finset (Fin n)))
  rw [h1, h2, Finset.card_univ, Fintype.card_fin]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc ∑ m ∈ Finset.range (n + 1), n.choose m • (if m ≤ ℓ then (1:ℝ) else 0)
      ≤ ∑ m ∈ Finset.range (ℓ + 1), (n : ℝ) ^ ℓ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun m => m ≤ ℓ)]
        have h0 : ∑ m ∈ (Finset.range (n + 1)).filter (fun m => ¬ m ≤ ℓ),
            n.choose m • (if m ≤ ℓ then (1:ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          rw [Finset.mem_filter] at hm; simp [hm.2]
        rw [h0, add_zero]
        calc ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m ≤ ℓ),
              n.choose m • (if m ≤ ℓ then (1:ℝ) else 0)
            ≤ ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m ≤ ℓ), (n : ℝ) ^ ℓ := by
              apply Finset.sum_le_sum
              intro m hm
              rw [Finset.mem_filter] at hm
              rw [if_pos hm.2, nsmul_eq_mul, mul_one]
              calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow n m
                _ ≤ (n : ℝ) ^ ℓ := pow_le_pow_right₀ hn' hm.2
          _ ≤ ∑ m ∈ Finset.range (ℓ + 1), (n : ℝ) ^ ℓ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm; rw [Finset.mem_filter] at hm; rw [Finset.mem_range]; omega
              · intro m _ _; positivity
    _ = (ℓ + 1) * (n : ℝ) ^ ℓ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma card_Rg_le (ℓ : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (Rg n ℓ F) : ℝ) ≤ (ℓ + 1) * (n : ℝ) ^ ℓ * (Fintype.card F : ℝ) ^ ℓ := by
  rw [card_Rg]
  have hq : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  calc ∑ I ∈ Sset n ℓ, (Fintype.card F : ℝ) ^ I.card ≤ ∑ _I ∈ Sset n ℓ, (Fintype.card F : ℝ) ^ ℓ := by
        apply Finset.sum_le_sum
        intro I hI
        unfold Sset at hI; rw [Finset.mem_filter] at hI
        exact pow_le_pow_right₀ hq hI.2
    _ = ((Sset n ℓ).card : ℝ) * (Fintype.card F : ℝ) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ + 1) * (n : ℝ) ^ ℓ * (Fintype.card F : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right (card_Sset_le ℓ hn) (by positivity)

/-- Qubits used by the DQI program. -/
noncomputable def NQD (n ℓ : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℕ :=
  Nat.log 2 (Fintype.card (Rg n ℓ F)) + 1

lemma card_Rg_le_qubits (ℓ : ℕ) :
    Fintype.card (Rg n ℓ F) ≤ Fintype.card (QAlgorithms.Qubits (NQD n ℓ F)) := by
  have : Fintype.card (QAlgorithms.Qubits (NQD n ℓ F)) = 2 ^ (NQD n ℓ F) := by
    simp [QAlgorithms.Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [this]
  exact (Nat.lt_pow_succ_log_self (by norm_num) _).le

noncomputable def iotaD (n ℓ : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Rg n ℓ F ↪ QAlgorithms.Qubits (NQD n ℓ F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (card_Rg_le_qubits ℓ))

end dmem

section dmem2

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma logb_le_self_real (x : ℕ) : log₂ (x : ℝ) ≤ x := QUB.logb_two_nat_le x

lemma memD_bound (ψ : AddChar F ℂ) (hψ : ∃ a, ψ a ≠ 1) (α : Fin n ↪ F) (d ℓ : ℕ) (hℓ : 2 * ℓ < d)
    (c : ℕ → ℝ) (hc : ∑ I ∈ Sset n ℓ, c I.card ^ 2 = 1)
    (hn : 2 ≤ n) (hq : Fintype.card F = n + 1) :
    ((progD (iotaD n ℓ F) c hc (Tker ψ α d ℓ)
      (fun v => Tker_contraction ψ hψ α d ℓ hℓ v)).memoryBits : ℝ) ≤ 21 * d * log₂ n := by
  unfold PolynomialProgram.memoryBits
  have hqq : (progD (iotaD n ℓ F) c hc (Tker ψ α d ℓ)
      (fun v => Tker_contraction ψ hψ α d ℓ hℓ v)).q = NQD n ℓ F := rfl
  rw [hqq]
  have hn1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlogn : 1 ≤ log₂ (n : ℝ) := by
    unfold log₂
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_one]; exact hn1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hℓd : (2 * ℓ : ℝ) ≤ d := by exact_mod_cast (show 2 * ℓ ≤ d by omega)
  have hlogq : log₂ ((Fintype.card F : ℕ) : ℝ) ≤ 1 + log₂ n := by
    rw [hq]
    unfold log₂
    calc Real.logb 2 (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (2 * n) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          push_cast; linarith
      _ = 1 + Real.logb 2 n := by
          rw [Real.logb_mul (by norm_num) hn0.ne', Real.logb_self_eq_one (by norm_num)]
  -- qubits
  have hNQ : (NQD n ℓ F : ℝ) ≤ d * log₂ n + d + 2 := by
    unfold NQD
    push_cast
    have hcard0 : Fintype.card (Rg n ℓ F) ≠ 0 := by
      have : 0 < Fintype.card (Rg n ℓ F) := by
        apply Fintype.card_pos_iff.mpr
        refine ⟨⟨fun _ => none, ?_⟩⟩
        unfold sparseO; simp
      omega
    have h1 := QUB.natlog_le_logb (Fintype.card (Rg n ℓ F)) hcard0
    have h2 : log₂ (Fintype.card (Rg n ℓ F) : ℝ) ≤
        log₂ (((ℓ + 1 : ℕ) : ℝ)) + ℓ * log₂ (n : ℝ) + ℓ * log₂ ((Fintype.card F : ℕ) : ℝ) := by
      have hb := card_Rg_le (F := F) ℓ (by omega : 1 ≤ n)
      have hpos : (0:ℝ) < Fintype.card (Rg n ℓ F) := by exact_mod_cast Nat.pos_of_ne_zero hcard0
      have hqpos : (0:ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
      unfold log₂
      calc Real.logb 2 (Fintype.card (Rg n ℓ F) : ℝ)
          ≤ Real.logb 2 ((ℓ + 1) * (n : ℝ) ^ ℓ * (Fintype.card F : ℝ) ^ ℓ) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hb
        _ = Real.logb 2 (((ℓ + 1 : ℕ) : ℝ)) + ℓ * Real.logb 2 n + ℓ * Real.logb 2 (Fintype.card F) := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
              Real.logb_pow, Real.logb_pow]
            push_cast; ring
    have h3 := logb_le_self_real (ℓ + 1)
    have h4 : (ℓ : ℝ) * log₂ ((Fintype.card F : ℕ) : ℝ) ≤ ℓ * (1 + log₂ n) :=
      mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg ℓ)
    have h1' : (Nat.log 2 (Fintype.card (Rg n ℓ F)) : ℝ) ≤ log₂ (Fintype.card (Rg n ℓ F) : ℝ) := h1
    push_cast at h3 h2
    have h5 : (ℓ : ℝ) * log₂ n * 2 ≤ d * log₂ n := by nlinarith
    have h6 : (Nat.log 2 (Fintype.card (Rg n ℓ F)) : ℝ) ≤
        ((ℓ : ℝ) + 1) + ℓ * log₂ n + ℓ * (1 + log₂ n) := by linarith
    nlinarith
  -- output label length
  have hcardO : (Fintype.card (Option (Coefficients F d)) : ℝ) = (Fintype.card F : ℝ) ^ d + 1 := by
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hlogO : log₂ (Fintype.card (Option (Coefficients F d))) ≤ 1 + d * (1 + log₂ n) := by
    rw [hcardO]
    have hq1 : (1:ℝ) ≤ (Fintype.card F : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    calc log₂ ((Fintype.card F : ℝ) ^ d + 1) ≤ log₂ (2 * (Fintype.card F : ℝ) ^ d) := by
          unfold log₂
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + d * log₂ ((Fintype.card F : ℕ) : ℝ) := by
          unfold log₂
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            Real.logb_pow]
      _ ≤ 1 + d * (1 + log₂ n) := by
          have := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg d)
          linarith
  have hceil : (⌈log₂ (Fintype.card (Option (Coefficients F d)))⌉₊ : ℝ) ≤
      2 + d * (1 + log₂ n) := by
    have h0 : 0 ≤ log₂ (Fintype.card (Option (Coefficients F d))) := by
      unfold log₂
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast Fintype.card_pos
    have := Nat.ceil_lt_add_one h0
    linarith
  push_cast
  have hdl : (1:ℝ) ≤ d * log₂ n := by nlinarith
  nlinarith

end dmem2

section params

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement

lemma rhoS_pos (n ℓ : ℕ) (s0 s1 : ℝ) (hs0 : 0 < s0) : 0 < rhoS n ℓ s0 s1 := by
  unfold rhoS
  have hE : (∅ : Finset (Fin n)) ∈ Sset n ℓ := by unfold Sset; simp
  calc (0:ℝ) < (s0 ^ (n - (∅ : Finset (Fin n)).card) * s1 ^ (∅ : Finset (Fin n)).card) ^ 2 := by
        simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]; positivity
    _ ≤ _ := Finset.single_le_sum (f := fun I : Finset (Fin n) => (s0 ^ (n - I.card) * s1 ^ I.card) ^ 2)
        (fun I _ => sq_nonneg _) hE

lemma sum_cS_sq (n ℓ : ℕ) (s0 s1 : ℝ) (hρ : 0 < rhoS n ℓ s0 s1) :
    ∑ I ∈ Sset n ℓ, cS n ℓ s0 s1 I.card ^ 2 = 1 := by
  have : ∀ k, cS n ℓ s0 s1 k ^ 2 = (s0 ^ (n - k) * s1 ^ k) ^ 2 / rhoS n ℓ s0 s1 := by
    intro k; unfold cS; rw [div_pow, Real.sq_sqrt hρ.le]
  simp_rw [this]
  rw [← Finset.sum_div]
  exact div_self hρ.ne'

/-- The success-margin computation for `η = d/(8n)`. -/
lemma margin (n d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) (hbig : (400:ℝ) ≤ d * n) :
    let η : ℝ := d / (8 * n)
    let s0 := Real.sqrt (1 - η)
    let s1 := Real.sqrt η
    (target n d : ℝ) < n * ((s0 + s1) ^ 2 / 2) ∧
      (n / 4) / (n * ((s0 + s1) ^ 2 / 2) - target n d) ^ 2 ≤ 16 / d := by
  intro η s0 s1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans hd1 hdn)
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hdn' : (d:ℝ) ≤ n := by exact_mod_cast hdn
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 8 := by
    show (d:ℝ) / (8 * n) ≤ 1 / 8
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs0 : s0 ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  have hs1 : s1 ^ 2 = η := Real.sq_sqrt hη0.le
  have hs0p : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs1p : 0 ≤ s1 := Real.sqrt_nonneg _
  have hm : n * ((s0 + s1) ^ 2 / 2) = n / 2 + n * (s0 * s1) := by
    have : (s0 + s1) ^ 2 = 1 + 2 * (s0 * s1) := by nlinarith [hs0, hs1]
    rw [this]; ring
  set R := Real.sqrt (d * n) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = d * n := Real.sq_sqrt (by positivity)
  have hR20 : 20 ≤ R := by
    rw [hR, show (20:ℝ) = Real.sqrt 400 by rw [show (400:ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hbig
  -- n s0 s1 ≥ (3/10) R
  have hkey : (3 / 10) * R ≤ n * (s0 * s1) := by
    have h1 : ((3 / 10) * R) ^ 2 ≤ (n * (s0 * s1)) ^ 2 := by
      have : (n * (s0 * s1)) ^ 2 = n ^ 2 * ((1 - η) * η) := by
        rw [mul_pow, mul_pow, hs0, hs1]
      rw [this, mul_pow, hRsq]
      have hηv : η = d / (8 * n) := rfl
      have : (n:ℝ) ^ 2 * ((1 - η) * η) = (1 - η) * (d * n / 8) := by
        rw [hηv]; field_simp
      rw [this]
      nlinarith
    have hpos : 0 ≤ n * (s0 * s1) := by positivity
    nlinarith [sq_nonneg ((3 / 10) * R - n * (s0 * s1)), sq_nonneg ((3/10) * R + n * (s0 * s1))]
  have hτ : (target n d : ℝ) ≤ n / 2 + R / 8 + 1 := by
    unfold target
    have h0 : 0 ≤ (n : ℝ) / 2 + Real.sqrt ((d : ℝ) * n) / 8 := by positivity
    have := Nat.ceil_lt_add_one h0
    rw [← hR] at this; linarith
  have hgap : R / 8 ≤ n * ((s0 + s1) ^ 2 / 2) - target n d := by
    rw [hm]; linarith
  refine ⟨by linarith, ?_⟩
  have hR8 : 0 < R / 8 := by linarith
  calc ((n:ℝ) / 4) / ((n:ℝ) * ((s0 + s1) ^ 2 / 2) - (target n d : ℝ)) ^ 2 ≤
        ((n:ℝ) / 4) / (R / 8) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hR8.le hgap 2
    _ = 16 / (d:ℝ) := by
        rw [div_pow, hRsq]
        have : (0:ℝ) < d := by linarith
        field_simp; ring

end params

section dfinal

lemma D_le (n dd ℓ : ℕ) (hd1 : 1 ≤ dd) (hdn : dd ≤ n) (hℓ : ℓ = (dd - 1) / 2) (q : ℝ) (hq : (n:ℝ) + 1 = q) :
    let η : ℝ := dd / (8 * n)
    2 * (ℓ / q) + 4 * (1 - rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η)) + 1 / n ≤
      dd / n + 4 * Real.exp (-(dd : ℝ) / 4) + 1 / n := by
  intro η
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans hd1 hdn)
  have hd1' : (1:ℝ) ≤ dd := by exact_mod_cast hd1
  have hdn' : (dd:ℝ) ≤ n := by exact_mod_cast hdn
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    show (dd:ℝ) / (8 * n) ≤ 1
    rw [div_le_one (by positivity)]; linarith
  have h1 : 2 * ((ℓ:ℝ) / q) ≤ dd / n := by
    have h2l : (2 * ℓ : ℝ) ≤ dd := by
      have : 2 * ℓ ≤ dd := by omega
      exact_mod_cast this
    rw [← hq]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 := tail_bound (n := n) η hη0 hη1 ℓ
  have h3 : -(ℓ + 1 : ℝ) + (Real.exp 1 - 1) * n * η ≤ -(dd : ℝ) / 4 := by
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have hnη : (n:ℝ) * η = dd / 8 := by
      show (n:ℝ) * (dd / (8 * n)) = dd / 8
      field_simp
    have hl : (dd : ℝ) / 2 ≤ ℓ + 1 := by
      have : dd ≤ 2 * ℓ + 2 := by omega
      have : (dd:ℝ) ≤ 2 * ℓ + 2 := by exact_mod_cast this
      linarith
    have : (Real.exp 1 - 1) * n * η = (Real.exp 1 - 1) * (dd / 8) := by rw [mul_assoc, hnη]
    rw [this]
    have hepos : 0 < Real.exp 1 - 1 := by have := Real.add_one_lt_exp (one_ne_zero); linarith
    nlinarith
  have h4 : 1 - rhoS n ℓ (Real.sqrt (1 - η)) (Real.sqrt η) ≤ Real.exp (-(dd : ℝ) / 4) :=
    le_trans h2 (Real.exp_le_exp.mpr h3)
  linarith

end dfinal

end DQI

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement
open Filter Topology

theorem solution (d : ℕ → ℕ) (hd : DegreeFamily d)
    (hlarge : Tendsto (fun n => (d n : ℝ)) opiAtTop Filter.atTop)
    (hsmall : Tendsto (fun n => (d n : ℝ) / (n : ℝ)) opiAtTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∃ ε : ℕ → ℝ,
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε opiAtTop (𝓝 0) ∧
      ∀ n : ℕ, N ≤ n → ∀ hn : AdmissibleLength n,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
      Fintype.card F = n + 1 → ∀ α : Fin n ↪ F, (∀ i, α i ≠ 0) →
      ∃ Q : PolynomialProgram n (d n) F,
        (Q.memoryBits : ℝ) ≤ K * (d n : ℝ) * log₂ (n : ℝ) ∧
        ∀ π : Order n F, 1 - ε n ≤ Q.successAtOrder α (target n (d n)) π := by
  have hev : ∀ᶠ n in opiAtTop, (400:ℝ) ≤ d n := hlarge.eventually (Filter.eventually_ge_atTop 400)
  rw [opiAtTop, Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨21, by norm_num, N, fun n => 16 / (d n : ℝ) +
    2 * Real.sqrt ((d n : ℝ) / n + 4 * Real.exp (-(d n : ℝ) / 4) + 1 / n),
    fun n => by positivity, ?_, ?_⟩
  · have h1 : Tendsto (fun n => 16 / (d n : ℝ)) opiAtTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlarge
    have h2 : Tendsto (fun n => Real.exp (-(d n : ℝ) / 4)) opiAtTop (𝓝 0) := by
      have h := (tendsto_neg_atTop_atBot.comp (hlarge.atTop_div_const (show (0:ℝ) < 4 by norm_num)))
      refine (Real.tendsto_exp_atBot.comp h).congr (fun n => ?_)
      simp only [Function.comp, neg_div]
    have h3 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) opiAtTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left
    have h4 := (hsmall.add (h2.const_mul 4)).add h3
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    have h6 := h1.add (h5.const_mul 2)
    simp only [mul_zero, add_zero, Real.sqrt_zero] at h6
    exact h6
  · intro n hnN hn F _ _ _ _ hq α _
    have hd400 : (400:ℝ) ≤ d n := hN n hnN hn
    obtain ⟨hd1, hdn⟩ := hd n hn
    have hdn' : (d n : ℝ) ≤ n := by exact_mod_cast hdn
    have hn2 : 2 ≤ n := by
      have : (2:ℝ) ≤ n := by linarith
      exact_mod_cast this
    set η : ℝ := (d n : ℝ) / (8 * n) with hη
    have hn0 : (0:ℝ) < n := by linarith
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := by
      rw [hη, div_lt_one (by positivity)]; linarith
    set s0 := Real.sqrt (1 - η) with hs0d
    set s1 := Real.sqrt η with hs1d
    set ℓ := (d n - 1) / 2 with hℓd
    have hs : s0 ^ 2 + s1 ^ 2 = 1 := by
      rw [hs0d, hs1d, Real.sq_sqrt (by linarith), Real.sq_sqrt hη0.le]; ring
    have hs0p : 0 < s0 := Real.sqrt_pos.mpr (by linarith)
    have hρ : 0 < DQI.rhoS n ℓ s0 s1 := DQI.rhoS_pos n ℓ s0 s1 hs0p
    have hc := DQI.sum_cS_sq n ℓ s0 s1 hρ
    obtain ⟨ψ, hψ1⟩ : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 := AddChar.exists_apply_ne_zero.mpr one_ne_zero
    have hψ : ∃ a, ψ a ≠ 1 := ⟨1, hψ1⟩
    have hℓ : 2 * ℓ < d n := by omega
    refine ⟨DQI.progD (DQI.iotaD n ℓ F) (DQI.cS n ℓ s0 s1) hc (DQI.Tker ψ α (d n) ℓ)
      (fun v => DQI.Tker_contraction ψ hψ α (d n) ℓ hℓ v), ?_, fun π => ?_⟩
    · exact DQI.memD_bound ψ hψ α (d n) ℓ hℓ _ hc hn2 hq
    · have hbig : (400:ℝ) ≤ (d n : ℝ) * n := by nlinarith
      obtain ⟨hτ, hPw⟩ := DQI.margin n (d n) hd1 hdn hbig
      set D := 2 * ((ℓ : ℝ) / (Fintype.card F : ℝ)) + 4 * (1 - DQI.rhoS n ℓ s0 s1) + 1 / n with hDd
      have hρ1 : DQI.rhoS n ℓ s0 s1 ≤ 1 := DQI.rhoS_le_one ℓ s0 s1 hs
      have hD0 : 0 < D := by
        have : 0 ≤ 2 * ((ℓ : ℝ) / (Fintype.card F : ℝ)) := by positivity
        have : (0:ℝ) < 1 / n := by positivity
        rw [hDd]; linarith
      have hD : ∀ b : Fin n → F, ∑ H : Fin n × F → Bool,
          (DQI.GfB b ℓ (DQI.cS n ℓ s0 s1) H - DQI.FFB b s0 s1 H) ^ 2 ≤ DQI.N1 F ^ n * D := by
        intro b
        refine le_trans (DQI.D_bound b s0 s1 hs ℓ hρ) ?_
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg DQI.N1_pos.le n)
        rw [hDd]
        have : (0:ℝ) < 1 / n := by positivity
        linarith
      have hsucc := DQI.progD_success ψ hψ α (d n) ℓ hℓ (DQI.iotaD n ℓ F) s0 s1 hs hc
        (target n (d n)) hτ D hD0 hD π
      have hDle := DQI.D_le n (d n) ℓ hd1 hdn rfl (Fintype.card F : ℝ) (by rw [hq]; push_cast; ring)
      simp only at hDle
      have hsq : Real.sqrt D ≤ Real.sqrt ((d n : ℝ) / n + 4 * Real.exp (-(d n : ℝ) / 4) + 1 / n) :=
        Real.sqrt_le_sqrt hDle
      simp only
      linarith
