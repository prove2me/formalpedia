-- Prove2me | solution 1 for CatalyticQEC.canonical_codespace
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:00:26.035501+00:00
-- url     : https://prove2.me/submissions/ad98e7d5-4ea0-4e63-9dda-4117a64d555b

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

open CatalyticQEC

namespace P2M_c2b576b4

lemma z2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma z2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z; decide

def f1 (z x a : ZMod 2) : ℂ := pauli1 z x a (a + x)

lemma pauli1_apply (z x a b : ZMod 2) : pauli1 z x a b = if b = a + x then f1 z x a else 0 := by
  rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [f1, pauli1, pauliX, pauliZ, pauliY, Matrix.one_apply] <;> decide

noncomputable def ph {ι : Type} [Fintype ι] (u : SympVec ι) (a : Bits ι) : ℂ :=
  ∏ i, f1 (u.1 i) (u.2 i) (a i)

lemma pauliN_apply {ι : Type} [Fintype ι] (u : SympVec ι) (a b : Bits ι) :
    pauliN u a b = if b = a + u.2 then ph u a else 0 := by
  unfold pauliN ph
  split_ifs with h
  · subst h
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [pauli1_apply]; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pauli1_apply, if_neg (by simpa using hi)])

lemma pauli2_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (p : SympVec ι × SympVec κ)
    (ψ : Bits ι × Bits κ → ℂ) (x : Bits ι) (y : Bits κ) :
    (pauli2 p *ᵥ ψ) (x, y) = ph p.1 x * ph p.2 y * ψ (x + p.1.2, y + p.2.2) := by
  simp only [mulVec, dotProduct, pauli2, kroneckerMap_apply, pauliN_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (x + p.1.2) (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (y + p.2.2) (fun b _ hb => by simp [hb]) (by simp)]
  simp


lemma f1_00 (a : ZMod 2) : f1 0 0 a = 1 := by
  rcases z2_cases a with rfl | rfl <;> simp [f1, pauli1, Matrix.one_apply]

lemma f1_z0 (z : ZMod 2) : f1 z 0 0 = 1 := by
  rcases z2_cases z with rfl | rfl <;> simp [f1, pauli1, pauliZ, Matrix.one_apply]

lemma f1_sq (z x a : ZMod 2) : f1 z x a * f1 z x a = if z = 1 ∧ x = 1 then -1 else 1 := by
  rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    rcases z2_cases a with rfl | rfl <;> simp [f1, pauli1, pauliX, pauliZ, pauliY, Matrix.one_apply]

lemma f1_Z1 : f1 1 0 1 = -1 := by simp [f1, pauli1, pauliZ]

lemma f1_ZZ (a b : ZMod 2) (h : a ≠ b) : f1 1 0 a * f1 1 0 b = -1 := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp_all [f1, pauli1, pauliZ]

lemma f1_X (a : ZMod 2) : f1 0 1 a = 1 := by
  rcases z2_cases a with rfl | rfl <;> simp [f1, pauli1, pauliX]

def chi (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

lemma chi_add (s t : ZMod 2) : chi (s + t) = chi s * chi t := by
  rcases z2_cases s with rfl | rfl <;> rcases z2_cases t with rfl | rfl <;> simp [chi]; decide

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_sum {ι : Type} [Fintype ι] (t : ι → ZMod 2) : ∏ i, chi (t i) = chi (∑ i, t i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, chi_add, ih]

lemma f1_comm (z x z' x' a : ZMod 2) :
    f1 z x a * f1 z' x' (a + x) = chi (z * x' - z' * x) * (f1 z' x' a * f1 z x (a + x')) := by
  rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    rcases z2_cases z' with rfl | rfl <;> rcases z2_cases x' with rfl | rfl <;>
    rcases z2_cases a with rfl | rfl <;>
    simp [f1, pauli1, pauliX, pauliZ, pauliY, Matrix.one_apply, chi] <;> decide

lemma ph_comm {ι : Type} [Fintype ι] (u u' : SympVec ι) (a : Bits ι) :
    ph u a * ph u' (a + u.2) = chi (sp u u') * (ph u' a * ph u (a + u'.2)) := by
  unfold ph sp
  rw [← chi_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  exact f1_comm _ _ _ _ _

lemma pauli2_comm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p q : SympVec ι × SympVec κ) (h : sp2 p q = 0) : pauli2 p * pauli2 q = pauli2 q * pauli2 p := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro ψ
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  funext ⟨x, y⟩
  rw [pauli2_mulVec, pauli2_mulVec, pauli2_mulVec, pauli2_mulVec]
  have e1 : x + p.1.2 + q.1.2 = x + q.1.2 + p.1.2 := by abel
  have e2 : y + p.2.2 + q.2.2 = y + q.2.2 + p.2.2 := by abel
  rw [e1, e2]
  have h1 := ph_comm p.1 q.1 x
  have h2 := ph_comm p.2 q.2 y
  have hc : chi (sp p.1 q.1) * chi (sp p.2 q.2) = 1 := by
    rw [← chi_add]; unfold sp2 at h; rw [h, chi_zero]
  linear_combination (ph p.2 y * ph q.2 (y + p.2.2) * ψ (x + q.1.2 + p.1.2, y + q.2.2 + p.2.2)) * h1 +
    (chi (sp p.1 q.1) * (ph q.1 x * ph p.1 (x + q.1.2)) * ψ (x + q.1.2 + p.1.2, y + q.2.2 + p.2.2)) * h2 +
    (ph q.1 x * ph p.1 (x + q.1.2) * (ph q.2 y * ph p.2 (y + q.2.2)) *
      ψ (x + q.1.2 + p.1.2, y + q.2.2 + p.2.2)) * hc


def J {k ℓ c : ℕ} (m : Bits (Fin k)) (y : Bits (Fin c)) : Bits (CanonReg k ℓ c) :=
  Sum.elim m (Sum.elim 0 y)

lemma canonU0_apply (k ℓ c : ℕ) (x : Bits (CanonReg k ℓ c)) (m : Bits (Fin k)) (y : Bits (Fin c)) :
    canonU0 k ℓ c x (m, y) = if x = J m y then 1 else 0 := by
  unfold canonU0
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext i
    rcases i with i | i | i
    · exact congrFun h1 i
    · exact congrFun h2 i
    · exact congrFun h3 i
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

noncomputable def sc (c : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ c)⁻¹

lemma sc_ne_zero (c : ℕ) : sc c ≠ 0 := by
  unfold sc
  apply inv_ne_zero
  apply pow_ne_zero
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

lemma canonEnc_apply (k ℓ c : ℕ) (x : Bits (CanonReg k ℓ c)) (y : Bits (Fin c)) (m : Bits (Fin k)) :
    canonEnc k ℓ c (x, y) m = if x = J m y then sc c else 0 := by
  simp only [canonEnc, eaEncIso, Matrix.mul_apply, Matrix.kroneckerMap_apply, appendEbits, ebitVec,
    Fintype.sum_prod_type, Matrix.one_apply, Fintype.card_fin]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, mul_one]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : b = z
    · subst h1; simp [Ne.symm hb]
    · simp [h1]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [canonU0_apply, sc]

lemma J_inl {k ℓ c : ℕ} (m : Bits (Fin k)) (y : Bits (Fin c)) :
    (fun i => (J (ℓ := ℓ) m y) (Sum.inl i)) = m := rfl

lemma canonEnc_mulVec (k ℓ c : ℕ) (φ : Bits (Fin k) → ℂ) (x : Bits (CanonReg k ℓ c))
    (y : Bits (Fin c)) :
    (canonEnc k ℓ c *ᵥ φ) (x, y) =
      if x = J (fun i => x (Sum.inl i)) y then sc c * φ (fun i => x (Sum.inl i)) else 0 := by
  simp only [mulVec, dotProduct, canonEnc_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (fun i => x (Sum.inl i))]
  · intro m _ hm
    rw [if_neg]
    rintro rfl
    exact hm rfl
  · simp

/-- Parametrization of `span(rows of F_aug)`. -/
def Elin (k ℓ c : ℕ) : ((Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2)) →ₗ[ZMod 2]
    (SympVec (CanonReg k ℓ c) × SympVec (Fin c)) where
  toFun v := ((Sum.elim 0 (Sum.elim v.1 v.2.1), Sum.elim 0 (Sum.elim 0 v.2.2)), (v.2.1, v.2.2))
  map_add' v v' := by
    ext i <;> (try rcases i with i | i | i) <;> simp
  map_smul' r v := by
    ext i <;> (try rcases i with i | i | i) <;> simp

noncomputable def sig {k ℓ c : ℕ} (w : SympVec (CanonReg k ℓ c) × SympVec (Fin c)) : ℂ :=
  ∏ j, (if w.2.1 j = 1 ∧ w.2.2 j = 1 then -1 else 1)

lemma phase_J {k ℓ c : ℕ} (v : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2))
    (m : Bits (Fin k)) (y : Bits (Fin c)) :
    ph (Elin k ℓ c v).1 (J m y) * ph (Elin k ℓ c v).2 y = sig (Elin k ℓ c v) := by
  obtain ⟨zA, zE, xE⟩ := v
  simp only [ph, sig, Elin, LinearMap.coe_mk, AddHom.coe_mk, Fintype.prod_sum_type, J,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, f1_00, f1_z0, Finset.prod_const_one, one_mul]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => f1_sq _ _ _)

lemma J_shift {k ℓ c : ℕ} (m : Bits (Fin k)) (y d : Bits (Fin c)) :
    J (ℓ := ℓ) m (y + d) = J m y + Sum.elim (0 : Bits (Fin k)) (Sum.elim (0 : Bits (Fin ℓ)) d) := by
  funext i; rcases i with i | i | i <;> simp [J]

/-- (A): every `N_w`, `w ∈ span`, acts on the codespace as the scalar `sig w`. -/
lemma act_codespace {k ℓ c : ℕ} (φ : Bits (Fin k) → ℂ)
    (v : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2)) :
    pauli2 (Elin k ℓ c v) *ᵥ (canonEnc k ℓ c *ᵥ φ) = sig (Elin k ℓ c v) • (canonEnc k ℓ c *ᵥ φ) := by
  funext ⟨x, y⟩
  rw [pauli2_mulVec, Pi.smul_apply, canonEnc_mulVec, canonEnc_mulVec, smul_eq_mul]
  have hd : (Elin k ℓ c v).1.2 = Sum.elim (0 : Bits (Fin k)) (Sum.elim (0 : Bits (Fin ℓ)) v.2.2) := rfl
  have hb : (Elin k ℓ c v).2.2 = v.2.2 := rfl
  have hinl : (fun i => (x + (Elin k ℓ c v).1.2) (Sum.inl i)) = fun i => x (Sum.inl i) := by
    funext i; simp [hd]
  rw [hinl, hb, J_shift, hd]
  have hiff : x + Sum.elim (0 : Bits (Fin k)) (Sum.elim (0 : Bits (Fin ℓ)) v.2.2) =
      J (fun i => x (Sum.inl i)) y + Sum.elim (0 : Bits (Fin k)) (Sum.elim (0 : Bits (Fin ℓ)) v.2.2) ↔
        x = J (fun i => x (Sum.inl i)) y :=
    add_left_inj _
  by_cases h : x = J (fun i => x (Sum.inl i)) y
  · rw [if_pos (hiff.mpr h), if_pos h]
    have := phase_J v (fun i => x (Sum.inl i)) y
    rw [← h] at this
    rw [this]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp

lemma ph_zero {ι : Type} [Fintype ι] (a : Bits ι) : ph (0 : SympVec ι) a = 1 := by
  simp [ph, f1_00]

lemma ph_Z {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (a : Bits ι) :
    ph ((Pi.single j 1, 0) : SympVec ι) a = f1 1 0 (a j) := by
  unfold ph
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, f1_00]
  · simp

lemma ph_X {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (a : Bits ι) :
    ph ((0, Pi.single j 1) : SympVec ι) a = 1 := by
  unfold ph
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i = j
  · subst hi; simp [f1_X]
  · simp [hi, f1_00]

lemma flip_inv {c : ℕ} {M : Type*} (g : (Fin c → ZMod 2) → M)
    (hg : ∀ y j, g (y + Pi.single j 1) = g y) (y : Fin c → ZMod 2) : g y = g 0 := by
  have key : ∀ d ∈ Submodule.span (ZMod 2) (Set.range (fun j : Fin c => (Pi.single j 1 : Fin c → ZMod 2))),
      ∀ y, g (y + d) = g y := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact fun y => hg y j
    | zero => intro y; simp
    | add x y _ _ hx hy => intro z; rw [← add_assoc, hy, hx]
    | smul r x _ hx =>
      intro y
      rcases z2_cases r with rfl | rfl
      · simp
      · simpa using hx y
  have hspan : Submodule.span (ZMod 2) (Set.range (fun j : Fin c => (Pi.single j 1 : Fin c → ZMod 2)))
      = ⊤ := by
    have h1 := (Pi.basisFun (ZMod 2) (Fin c)).span_eq
    have h2 : (⇑(Pi.basisFun (ZMod 2) (Fin c))) = fun j => (Pi.single j 1 : Fin c → ZMod 2) := by
      funext j; exact Pi.basisFun_apply _ _ j
    rwa [h2] at h1
  have := key y (by rw [hspan]; trivial) 0
  simpa using this

/-- (B): the joint `+1` eigenspace of the rows lies in the codespace. -/
lemma eig_sub_codespace {k ℓ c : ℕ} (ψ : Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)
    (hψ : ∀ r, augOp (canonF k ℓ c) r *ᵥ ψ = ψ) : ψ ∈ codespace (canonEnc k ℓ c) := by
  have hZ1 : ∀ (i : Fin ℓ) x y, x (Sum.inr (Sum.inl i)) = 1 → ψ (x, y) = 0 := by
    intro i x y hx
    have := congrFun (hψ (Sum.inl i)) (x, y)
    simp only [augOp, canonF, hRows, bobRow, stdG] at this
    rw [pauli2_mulVec, ph_Z, ph_zero] at this
    simp only [Prod.snd_zero, add_zero, hx, f1_Z1, mul_one] at this
    linear_combination -this / 2
  have hZ2 : ∀ (j : Fin c) x y, x (Sum.inr (Sum.inr j)) ≠ y j → ψ (x, y) = 0 := by
    intro j x y hx
    have := congrFun (hψ (Sum.inr (Sum.inl j))) (x, y)
    simp only [augOp, canonF, hRows, bobRow, stdG] at this
    rw [pauli2_mulVec, ph_Z, ph_Z, f1_ZZ _ _ hx] at this
    simp only [add_zero] at this
    linear_combination -this / 2
  have hX : ∀ (j : Fin c) x y,
      ψ (x + Pi.single (Sum.inr (Sum.inr j)) 1, y + Pi.single j 1) = ψ (x, y) := by
    intro j x y
    have := congrFun (hψ (Sum.inr (Sum.inr j))) (x, y)
    simp only [augOp, canonF, hRows, bobRow, stdH] at this
    rw [pauli2_mulVec, ph_X, ph_X] at this
    simpa using this
  refine ⟨fun m => (sc c)⁻¹ * ψ (J m 0, 0), ?_⟩
  simp only [Matrix.toLin'_apply]
  funext ⟨x, y⟩
  rw [canonEnc_mulVec]
  split_ifs with h
  · rw [← mul_assoc, mul_inv_cancel₀ (sc_ne_zero c), one_mul]
    set m : Bits (Fin k) := fun i => x (Sum.inl i)
    have hg := flip_inv (fun y' => ψ (J m y', y')) (by
      intro y' j
      have hJ : J (ℓ := ℓ) m (y' + Pi.single j 1) = J m y' + Pi.single (Sum.inr (Sum.inr j)) 1 := by
        funext i; rcases i with i | i | i <;> simp [J, Pi.single_apply]
      rw [hJ, hX]) y
    rw [← h] at hg
    exact hg.symm
  · symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rcases i with i | i | j
    · exact absurd rfl hi
    · apply hZ1 i x y
      rcases z2_cases (x (Sum.inr (Sum.inl i))) with h0 | h0
      · exact absurd (by simp [J, h0]) hi
      · exact h0
    · exact hZ2 j x y (by simpa [J] using hi)


def pre {ℓ c : ℕ} : RowIdx ℓ c → (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2)
  | Sum.inl i => (Pi.single i 1, 0, 0)
  | Sum.inr (Sum.inl j) => (0, Pi.single j 1, 0)
  | Sum.inr (Sum.inr j) => (0, 0, Pi.single j 1)

lemma rows_eq {k ℓ c : ℕ} (r : RowIdx ℓ c) : (canonF k ℓ c r, bobRow r) = Elin k ℓ c (pre r) := by
  rcases r with i | j | j <;>
    simp only [canonF, hRows, bobRow, stdG, stdH, pre, Elin, LinearMap.coe_mk, AddHom.coe_mk] <;>
    ext x <;> (try rcases x with x | x | x) <;> simp [Pi.single_apply]

lemma sig_row {k ℓ c : ℕ} (r : RowIdx ℓ c) : sig (Elin k ℓ c (pre r)) = 1 := by
  unfold sig
  apply Finset.prod_eq_one
  intro j _
  rcases r with i | j' | j' <;>
    simp [pre, Elin, Pi.single_apply]

lemma sig_pm {k ℓ c : ℕ} (w : SympVec (CanonReg k ℓ c) × SympVec (Fin c)) :
    sig w = 1 ∨ sig w = -1 := by
  unfold sig
  apply Finset.prod_induction _ (fun x : ℂ => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · left; rfl
  · intro j _; split_ifs <;> simp

lemma sp2_Elin {k ℓ c : ℕ} (v v' : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2)) :
    sp2 (Elin k ℓ c v) (Elin k ℓ c v') = 0 := by
  obtain ⟨zA, zE, xE⟩ := v
  obtain ⟨zA', zE', xE'⟩ := v'
  simp only [sp2, sp, Elin, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero, zero_add]
  exact z2_add_self _

end P2M_c2b576b4

open P2M_c2b576b4 in
theorem solution (k ℓ c : ℕ) :
    ((codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) =
        {ψ | ∀ r, augOp (canonF k ℓ c) r *ᵥ ψ = ψ}) ∧
    (∀ r r', augOp (canonF k ℓ c) r * augOp (canonF k ℓ c) r' =
        augOp (canonF k ℓ c) r' * augOp (canonF k ℓ c) r) ∧
    (∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
      ∀ w' ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
        sp2 w w' = 0) ∧
    (∃ σ : SympVec (CanonReg k ℓ c) × SympVec (Fin c) → ℂ,
      (∀ w, σ w = 1 ∨ σ w = -1) ∧ (∀ r, σ (canonF k ℓ c r, bobRow r) = 1) ∧
      (codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) =
        {ψ | ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
          pauli2 w *ᵥ ψ = σ w • ψ}) ∧
    (1 ≤ c →
      (codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) ≠
        {ψ | ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
          pauli2 w *ᵥ ψ = ψ}) := by
  set S := Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))) with hS
  have hSle : S ≤ LinearMap.range (Elin k ℓ c) := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨pre r, (rows_eq r).symm⟩
  have hrowS : ∀ r, (canonF k ℓ c r, bobRow r) ∈ S := fun r => Submodule.subset_span ⟨r, rfl⟩
  have hA : ∀ ψ ∈ codespace (canonEnc k ℓ c), ∀ w ∈ S, pauli2 w *ᵥ ψ = sig w • ψ := by
    rintro ψ ⟨φ, rfl⟩ w hw
    obtain ⟨v, rfl⟩ := hSle hw
    simp only [Matrix.toLin'_apply]
    exact act_codespace φ v
  have hsig_row : ∀ r, sig (canonF k ℓ c r, bobRow r) = 1 := by
    intro r; rw [rows_eq]; exact sig_row r
  have hcode : ∀ ψ, ψ ∈ codespace (canonEnc k ℓ c) ↔ ∀ r, augOp (canonF k ℓ c) r *ᵥ ψ = ψ := by
    intro ψ
    constructor
    · intro hψ r
      have := hA ψ hψ _ (hrowS r)
      rw [hsig_row, one_smul] at this
      exact this
    · exact eig_sub_codespace ψ
  have hiso : ∀ w ∈ S, ∀ w' ∈ S, sp2 w w' = 0 := by
    intro w hw w' hw'
    obtain ⟨v, rfl⟩ := hSle hw
    obtain ⟨v', rfl⟩ := hSle hw'
    exact sp2_Elin v v'
  refine ⟨?_, ?_, hiso, ?_, ?_⟩
  · ext ψ; exact hcode ψ
  · intro r r'
    exact pauli2_comm _ _ (hiso _ (hrowS r) _ (hrowS r'))
  · refine ⟨sig, sig_pm, hsig_row, ?_⟩
    ext ψ
    constructor
    · intro hψ w hw; exact hA ψ hψ w hw
    · intro hψ
      rw [SetLike.mem_coe, hcode]
      intro r
      have := hψ _ (hrowS r)
      rwa [hsig_row, one_smul] at this
  · intro hc heq
    set ψ0 : Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ := canonEnc k ℓ c *ᵥ (Pi.single 0 1) with hψ0def
    have hψ0 : ψ0 ∈ codespace (canonEnc k ℓ c) := ⟨Pi.single 0 1, by simp [hψ0def]⟩
    set j0 : Fin c := ⟨0, hc⟩
    set w0 := Elin k ℓ c (0, Pi.single j0 1, Pi.single j0 1) with hw0def
    have hw0 : w0 ∈ S := by
      have : w0 = (canonF k ℓ c (Sum.inr (Sum.inl j0)), bobRow (ℓ := ℓ) (Sum.inr (Sum.inl j0))) +
          (canonF k ℓ c (Sum.inr (Sum.inr j0)), bobRow (ℓ := ℓ) (Sum.inr (Sum.inr j0))) := by
        rw [rows_eq, rows_eq, ← map_add, hw0def]
        congr 1
        simp [pre]
      rw [this]; exact S.add_mem (hrowS _) (hrowS _)
    have hsig0 : sig w0 = -1 := by
      rw [hw0def]
      unfold sig
      rw [Finset.prod_eq_single j0]
      · simp [Elin]
      · intro j _ hj; simp [Elin, hj]
      · simp
    have h1 : pauli2 w0 *ᵥ ψ0 = ψ0 := by
      have : ψ0 ∈ (codespace (canonEnc k ℓ c) : Set _) := hψ0
      rw [heq] at this
      exact this w0 hw0
    have h2 := hA ψ0 hψ0 w0 hw0
    rw [hsig0, h1] at h2
    have h3 : ψ0 (J 0 0, 0) = sc c := by
      rw [hψ0def, canonEnc_mulVec]
      have hJ : (fun i => (J (ℓ := ℓ) (0 : Bits (Fin k)) (0 : Bits (Fin c))) (Sum.inl i)) = 0 := rfl
      rw [hJ, if_pos rfl]
      simp
    have h4 := congrFun h2 (J 0 0, 0)
    rw [Pi.smul_apply, h3] at h4
    have : sc c = 0 := by linear_combination h4 / 2
    exact sc_ne_zero c this
