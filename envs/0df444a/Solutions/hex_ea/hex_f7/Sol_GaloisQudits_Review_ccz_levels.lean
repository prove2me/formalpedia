-- Prove2me | solution 1 for GaloisQudits.Review.ccz_levels
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T09:28:18.583371+00:00
-- url     : https://prove2.me/submissions/16183978-d1ba-40e3-b16a-34b898c2aa56

import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli
import Definitions.hex_0d.hex_7b.Def_GaloisQudits_Review_Gates

set_option autoImplicit false

open GaloisQudits.Review
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := x.val_lt
  by_cases h0 : x.val = 0
  · exact Or.inl ((x.val_eq_zero).1 h0)
  · exact Or.inr ((ZMod.val_eq_one (by decide) x).1 (by omega))

private theorem chi_add (x y : F) : chi F (x + y) = chi F x * chi F y := by
  unfold chi
  rw [map_add]
  rcases bit_cases (tr F x) with h | h <;> rcases bit_cases (tr F y) with h' | h' <;>
    norm_num [h, h', show (1 : ZMod 2) + 1 = 0 by decide]

private theorem chi_star (x : F) : star (chi F x) = chi F x := by
  unfold chi
  split <;> simp

private theorem chi_zero : chi F 0 = 1 := by simp [chi]

private theorem chi_sum (v : ι → F) :
    (∑ w : ι → F, chi F (w ⬝ᵥ v)) = if v = 0 then (Fintype.card (ι → F) : ℂ) else 0 := by
  classical
  by_cases hv : v = 0
  · subst v
    simp [chi_zero]
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod 2) F 1
    let u : ι → F := Pi.single i (y / v i)
    have hu : chi F (u ⬝ᵥ v) = -1 := by
      rw [show u ⬝ᵥ v = y by rw [show u = Pi.single i (y / v i) by rfl, single_dotProduct, div_mul_cancel₀ _ hi]]
      change tr F y = 1 at hy
      simp [chi, hy]
    have hsum := Equiv.sum_comp (Equiv.addRight u) (fun w : ι → F => chi F (w ⬝ᵥ v))
    change (∑ w : ι → F, chi F ((w + u) ⬝ᵥ v)) = _ at hsum
    simp_rw [add_dotProduct, chi_add, hu, mul_neg, mul_one, Finset.sum_neg_distrib] at hsum
    rw [neg_eq_iff_add_eq_zero, ← two_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

private theorem pauli_entry (a b i j : ι → F) :
    (pauliX a * pauliZ b) i j = if i = j + a then chi F (b ⬝ᵥ j) else 0 := by
  rw [pauliZ, Matrix.mul_diagonal, pauliX]
  split <;> simp

private theorem pauli_zx (a b : ι → F) :
    pauliZ b * pauliX a = chi F (b ⬝ᵥ a) • (pauliX a * pauliZ b) := by
  ext i j
  rw [pauliZ, Matrix.diagonal_mul, Matrix.smul_apply]
  change chi F (b ⬝ᵥ i) * pauliX a i j =
    chi F (b ⬝ᵥ a) * (pauliX a * pauliZ b) i j
  rw [pauli_entry]
  change chi F (b ⬝ᵥ i) * (if i = j + a then 1 else 0) = _
  by_cases h : i = j + a
  · rw [if_pos h, if_pos h, h, dotProduct_add, chi_add, mul_one, mul_comm]
  · simp [h]

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private theorem binary_sub (a b : ι → F) : a - b = a + b := by
  have : CharP F 2 := (Algebra.charP_iff (K := ZMod 2) (L := F) 2).mp inferInstance
  funext i
  exact CharTwo.sub_eq_add (a i) (b i)

private theorem binary_sub_self (a b : ι → F) : a + b = 0 ↔ a = b := by
  rw [← binary_sub, sub_eq_zero]

private theorem chi_square (a : F) : chi F a * chi F a = 1 := by
  unfold chi
  split <;> simp

private theorem chi_norm (a : F) : ‖chi F a‖ = 1 := by
  unfold chi
  split <;> simp [norm_one]

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private def monom (S : Finset ι) (v : ι → F) : F := ∏ i ∈ S, v i

private noncomputable def phaseDegree (k : ℕ) : Submodule F ((ι → F) → F) :=
  Submodule.span F {f | ∃ S : Finset ι, S.card ≤ k ∧ f = monom S}

private theorem monom_mem (S : Finset ι) {k : ℕ} (h : S.card ≤ k) :
    (monom S : (ι → F) → F) ∈ phaseDegree k := Submodule.subset_span ⟨S, h, rfl⟩

private theorem affine_mem (k : ℕ) (hk : 1 ≤ k) (c : F) (b : ι → F) :
    (fun v => c + b ⬝ᵥ v) ∈ phaseDegree k := by
  have h0 : (fun _ : ι → F => c) ∈ phaseDegree k := by
    convert (phaseDegree k : Submodule F ((ι → F) → F)).smul_mem c
      (monom_mem (F := F) (∅ : Finset ι) (by simp)) using 1
    funext v
    simp [monom, Pi.smul_apply, smul_eq_mul]
  have hb (i : ι) :
      (fun v : ι → F => b i * v i) ∈ phaseDegree k := by
    convert (phaseDegree k : Submodule F ((ι → F) → F)).smul_mem (b i)
      (monom_mem (F := F) {i} (by simpa)) using 1
    funext v
    simp [monom, Pi.smul_apply, smul_eq_mul]
  have hd : (fun v => b ⬝ᵥ v) ∈ phaseDegree k := by
    have hs := (phaseDegree k : Submodule F ((ι → F) → F)).sum_mem (fun i (_ : i ∈ Finset.univ) => hb i)
    convert hs using 1
    funext v
    simp [dotProduct, Finset.sum_apply]
  exact (phaseDegree k : Submodule F ((ι → F) → F)).add_mem h0 hd

private theorem degree_one_affine (f : (ι → F) → F) (h : f ∈ phaseDegree 1) :
    ∃ (c : F) (b : ι → F), f = fun v => c + b ⬝ᵥ v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨S, hS, rfl⟩
    by_cases h0 : S.card = 0
    · have hS0 := Finset.card_eq_zero.mp h0
      subst S
      exact ⟨1, 0, by funext v; simp [monom]⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      exact ⟨0, Pi.single i 1, by funext v; simp [monom, single_dotProduct]⟩
  · exact ⟨0, 0, by funext v; simp⟩
  · rintro f g _ _ ⟨c, a, rfl⟩ ⟨d, b, rfl⟩
    exact ⟨c+d, a+b, by funext v; simp only [Pi.add_apply, add_dotProduct]; abel⟩
  · rintro c f _ ⟨d, b, rfl⟩
    exact ⟨c*d, c • b, by funext v; simp [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_add]⟩

private theorem monom_translate (S : Finset ι) (a : ι → F) :
    (fun v => monom S (v + a)) =
      ∑ T ∈ S.powerset, (monom (S \ T) a) • (monom T : (ι → F) → F) := by
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monom, Pi.add_apply]
  rw [Finset.prod_add]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private def translation (a : ι → F) : ((ι → F) → F) →ₗ[F] ((ι → F) → F) where
  toFun f := fun v => f (v+a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem phase_translate {k : ℕ} (a : ι → F) {f : (ι → F) → F} (hf : f ∈ phaseDegree k) :
    translation a f ∈ phaseDegree k := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    change (fun v => monom S (v+a)) ∈ phaseDegree k
    rw [monom_translate]
    apply Submodule.sum_mem
    intro T hT
    exact Submodule.smul_mem _ _ (monom_mem T ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS))
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

private theorem phase_diff {k : ℕ} (a : ι → F) {f : (ι → F) → F} (hf : f ∈ phaseDegree (k+1)) :
    translation a f - f ∈ phaseDegree k := by
  let D : ((ι → F) → F) →ₗ[F] ((ι → F) → F) := translation a - LinearMap.id
  change D f ∈ phaseDegree k
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    change (fun v => monom S (v+a)) - monom S ∈ phaseDegree k
    rw [monom_translate, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S)]
    rw [Finset.sdiff_self, show monom (∅ : Finset ι) a = 1 by simp [monom], one_smul, add_sub_cancel_right]
    apply Submodule.sum_mem
    intro T hT
    have hs : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT), Finset.ne_of_mem_erase hT⟩
    exact Submodule.smul_mem _ _ (monom_mem T (by have := Finset.card_lt_card hs; omega))
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private noncomputable def phaseShift (f : (ι → F) → F) (a : ι → F) :
    Matrix (ι → F) (ι → F) ℂ :=
  fun u v => if u = v + a then chi F (f v) else 0

private theorem pauli_phase (a b : ι → F) :
    pauliX a * pauliZ b = phaseShift (fun v => b ⬝ᵥ v) a := by
  ext i j
  exact pauli_entry a b i j

private theorem phase_mul (f g : (ι → F) → F) (a b : ι → F) :
    phaseShift f a * phaseShift g b = phaseShift (fun v => g v + f (v+b)) (a+b) := by
  ext u v
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (v+b)]
  · change (if u = v + b + a then chi F (f (v+b)) else 0) *
        (if v+b = v+b then chi F (g v) else 0) =
      (if u = v + (a+b) then chi F (g v + f (v+b)) else 0)
    have he : u = v + b + a ↔ u = v + (a + b) := by
      rw [add_assoc, add_comm b a]
    simp only [if_pos rfl, he, chi_add]
    split <;> simp [mul_comm]
  · intro j _ hj
    simp [phaseShift, hj]
  · simp

private theorem phase_star (f : (ι → F) → F) (a : ι → F) :
    star (phaseShift f a) = phaseShift (fun v => f (v-a)) (-a) := by
  ext u v
  rw [Matrix.star_apply]
  change star (if v = u + a then chi F (f u) else 0) =
    (if u = v + -a then chi F (f (v-a)) else 0)
  have hiff : v = u + a ↔ u = v + -a := by rw [← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  by_cases hu : v = u + a
  · rw [if_pos hu, if_pos (hiff.mp hu), chi_star, hu, add_sub_cancel_right]
  · rw [if_neg hu, if_neg (fun h => hu (hiff.mpr h)), star_zero]

private theorem phase_ident :
    phaseShift (F := F) (ι := ι) (fun _ => 0) 0 = 1 := by
  ext u v
  simp [phaseShift, chi_zero, Matrix.one_apply]

private theorem phase_unit (f : (ι → F) → F) (a : ι → F) :
    phaseShift f a * star (phaseShift f a) = 1 := by
  rw [phase_star, phase_mul, add_neg_cancel]
  convert phase_ident (F := F) (ι := ι) using 2
  funext v
  have : CharP F 2 := (Algebra.charP_iff (K := ZMod 2) (L := F) 2).mp inferInstance
  rw [sub_eq_add_neg, CharTwo.add_self_eq_zero]

private theorem phase_conj (f g : (ι → F) → F) (a t : ι → F) :
    phaseShift f a * phaseShift g t * star (phaseShift f a) =
      phaseShift (fun v => f (v-a) + (g (v-a) + f (v-a+t))) t := by
  rw [phase_star, phase_mul, phase_mul, show a + t + -a = t by abel]
  simp only [sub_eq_add_neg]

private theorem complex_phase_mul_star (c : ℂ) (hc : ‖c‖ = 1) : c * star c = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hc]
  norm_num

private theorem strip_phase (c : ℂ) (hc : ‖c‖ = 1) (A P : Matrix (ι → F) (ι → F) ℂ) :
    (c • A) * P * star (c • A) = A * P * star A := by
  rw [star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, complex_phase_mul_star c hc,
    one_smul]

private theorem degree_phase_gate (k : ℕ) (hk : 1 ≤ k) (f : (ι → F) → F)
    (hf : f ∈ phaseDegree k) (a : ι → F) (c : ℂ) (hc : ‖c‖ = 1) :
    c • phaseShift f a ∈ cliffordHierarchy ι F k := by
  induction k using Nat.twoStepInduction generalizing f a c with
  | zero => omega
  | one =>
      obtain ⟨d, b, rfl⟩ := degree_one_affine f hf
      change c • phaseShift (fun v => d + b ⬝ᵥ v) a ∈ pauliGroup ι F
      refine ⟨c * chi F d, by rw [norm_mul, hc, chi_norm, one_mul], a, b, ?_⟩
      ext u v
      simp only [Matrix.smul_apply, pauli_entry, phaseShift, chi_add, smul_eq_mul]
      split <;> simp [mul_assoc]
  | more k _ ih =>
      change c • phaseShift f a ∈ Matrix.unitaryGroup _ ℂ ∧ _
      refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, complex_phase_mul_star c hc, one_smul,
          phase_unit]
      · rintro P ⟨d, hd, t, b, rfl⟩
        rw [strip_phase c hc, Matrix.mul_smul, Matrix.smul_mul, pauli_phase, phase_conj]
        apply ih (by omega) _ _ t d hd
        have hdiff := phase_translate (-a) (phase_diff t hf)
        have haff := affine_mem (ι := ι) (k+1) (by omega) (-(b ⬝ᵥ a)) b
        convert Submodule.add_mem _ hdiff haff using 1
        funext v
        change f (v-a) + (b ⬝ᵥ (v-a) + f (v-a+t)) =
          f (v + -a + t) - f (v + -a) + (-(b ⬝ᵥ a) + b ⬝ᵥ v)
        have : CharP F 2 := (Algebra.charP_iff (K := ZMod 2) (L := F) 2).mp inferInstance
        rw [dotProduct_sub, sub_eq_add_neg v a]
        simp only [CharTwo.sub_eq_add, CharTwo.neg_eq] <;> abel

private theorem phase_diagonal (f : (ι → F) → F) :
    phaseShift f 0 = Matrix.diagonal (fun v => chi F (f v)) := by
  ext u v
  by_cases h : u = v
  · subst u
    simp [phaseShift]
  · simp [phaseShift, Matrix.diagonal_apply_ne _ h, h]

private theorem phase_trace_affine (f : (ι → F) → F) (a : ι → F)
    (h : phaseShift f a ∈ pauliGroup ι F) :
    ∀ u v, chi F (f u) * chi F (f v) = chi F (f (u+v)) * chi F (f 0) := by
  obtain ⟨c, hc, b, d, he⟩ := h
  rw [pauli_phase] at he
  have hab : a = b := by
    have hh := congrArg (fun A : Matrix (ι → F) (ι → F) ℂ => A a 0) he
    by_contra! hn
    have hzero : chi F (f 0) = 0 := by simpa [phaseShift, Matrix.smul_apply, hn] using hh
    have hs := chi_square (f 0)
    rw [hzero, zero_mul] at hs
    exact zero_ne_one hs
  subst b
  have hs (v : ι → F) : chi F (f v) = c * chi F (d ⬝ᵥ v) := by
    have hh := congrArg (fun A : Matrix (ι → F) (ι → F) ℂ => A (v+a) v) he
    simpa [phaseShift, Matrix.smul_apply, smul_eq_mul] using hh
  intro u v
  rw [hs u, hs v, hs (u+v), hs 0, dotProduct_zero, chi_zero, dotProduct_add, chi_add]
  ring

end

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ γ : F, γ ≠ 0 →
      ccz γ ∈ cliffordHierarchy (Fin 3) F 3 ∧ ccz γ ∉ cliffordHierarchy (Fin 3) F 2) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ γ : F, γ ≠ 0 → ctrlZ l γ ∈ cliffordHierarchy (Fin l) F l) := by
  have hctrl (l : ℕ) (hl : 1 ≤ l) (γ : F) : ctrlZ l γ ∈ cliffordHierarchy (Fin l) F l := by
    let f : (Fin l → F) → F := fun v => γ * ∏ i, v i
    have hf : f ∈ phaseDegree l := by
      change γ • monom (Finset.univ : Finset (Fin l)) ∈ phaseDegree l
      exact Submodule.smul_mem _ _ (monom_mem _ (by simp))
    simpa only [one_smul, phase_diagonal, f, ctrlZ] using
      degree_phase_gate l hl f hf (0 : Fin l → F) 1 norm_one
  refine ⟨?_, fun l hl γ _ => hctrl l hl γ⟩
  intro γ hγ
  let f : (Fin 3 → F) → F := fun w => γ * w 0 * w 1 * w 2
  have hC : ccz γ = phaseShift f 0 := (phase_diagonal f).symm
  have hCe : ccz γ = ctrlZ 3 γ := by
    simp only [ccz, ctrlZ, Fin.prod_univ_three, mul_assoc]
  refine ⟨hCe.symm ▸ hctrl 3 (by decide) γ, ?_⟩
  rw [hC]
  intro h
  let t : Fin 3 → F := ![1, 0, 0]
  have hP : phaseShift (fun w => (0 : Fin 3 → F) ⬝ᵥ w) t ∈ pauliGroup (Fin 3) F := by
    refine ⟨1, norm_one, t, 0, ?_⟩
    rw [one_smul, pauli_phase]
  change _ ∧ ∀ P ∈ pauliGroup (Fin 3) F, _ at h
  have hbad := h.2 _ hP
  rw [phase_conj] at hbad
  simp only [sub_zero, zero_dotProduct, zero_add] at hbad
  obtain ⟨r, hr⟩ := Algebra.trace_surjective (ZMod 2) F 1
  change tr F r = 1 at hr
  let z := r / γ
  have hz : tr F (γ * z) = 1 := by rw [mul_comm, show z = r/γ by rfl, div_mul_cancel₀ _ hγ, hr]
  let u : Fin 3 → F := ![0, 1, 0]
  let v : Fin 3 → F := ![0, 0, z]
  have hfail := phase_trace_affine _ _ hbad u v
  norm_num [u, v, t, f, Pi.add_apply, chi, hz] at hfail
  have h0 : (![1, 1, 0] : Fin 3 → F) 2 = 0 := rfl
  have h1 : (![1, 1, z] : Fin 3 → F) 2 = z := rfl
  norm_num [h0, h1, hz] at hfail
