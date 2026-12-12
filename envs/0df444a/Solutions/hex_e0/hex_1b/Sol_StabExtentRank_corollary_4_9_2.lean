-- Prove2me | solution 2 for StabExtentRank.corollary_4_9
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:03:38.792562+00:00
-- url     : https://prove2.me/submissions/ff8559f7-4f0d-4617-ad27-c1952a1d7ee2

import Theorems.hex_1f.hex_a0.Thm_StabExtentRank_section_4_1_eq_4_3
import Theorems.hex_06.hex_98.Thm_StabExtentRank_lemma_2_2
import Theorems.hex_10.hex_ab.Thm_StabExtentRank_lemma_2_9
import Theorems.hex_0e.hex_e6.Thm_StabExtentRank_lemma_3_2

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/- Pauli and Choi identities, coefficient-norm lemmas, and the clustering argument
are adapted from queelius’s Prove2Me proofs of Theorem 3.5 and equation (4.3). -/

private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_1_add_1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_val_0 : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_1 : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; match v, hv with | 0, _ => left; rfl | 1, _ => right; rfl

private def toBits {n : ℕ} (f : Fin n → ZMod 2) : Bits n := fun i => decide (f i = 1)

private lemma bit_decide_eq (a : ZMod 2) : bit (decide (a = 1)) = a := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;> simp [bit, zmod2_0_ne_1]

private lemma decide_bit_eq (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> simp [bit, zmod2_0_ne_1]

private lemma I_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma prod_ite_neg_one {α : Type*} [Fintype α] (p : α → Bool) :
    (∏ i : α, if p i then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (Finset.univ.filter fun i => p i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma prod_ite_eq_zero {n : ℕ} (y z : Bits n) (f : Fin n → ℂ) :
    (∏ i : Fin n, if y i = z i then f i else 0) = if y = z then ∏ i : Fin n, f i else 0 := by
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin n, y i ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma sigma1_factor (a b : ZMod 2) (y x : Bool) :
    sigma1 a b y x =
      Complex.I ^ (a.val * b.val) *
        (if y = xor (decide (a = 1)) x then (if decide (b = 1) && x then (-1 : ℂ) else 1) else 0) := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_eq_smul_pauliMatrix {n : ℕ} (p : PBar n) :
    ∃ c : Fin 4, pauliW p = Complex.I ^ c.val • pauliMatrix (toBits p.1) (toBits p.2) := by
  let k := (∑ i : Fin n, (p.1 i).val * (p.2 i).val) % 4
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext y x
  simp only [pauliW, pauliMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp_rw [sigma1_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, I_pow_mod_four]
  congr 1
  change (∏ i : Fin n, if y i = xor (toBits p.1 i) (x i) then (if toBits p.2 i && x i then (-1 : ℂ) else 1) else 0) = _
  rw [prod_ite_eq_zero y (fun i => xor (toBits p.1 i) (x i))]
  by_cases h : y = fun i => xor (toBits p.1 i) (x i)
  · rw [if_pos h, if_pos h]; exact prod_ite_neg_one (fun i => toBits p.2 i && x i)
  · rw [if_neg h, if_neg h]

private lemma pauliW_mem_pauliGroupSet {n : ℕ} (p : PBar n) :
    pauliW p ∈ pauliGroupSet n := by
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  exact ⟨c, toBits p.1, toBits p.2, hc⟩

private lemma pauliGroupSet_eq_pauliGroup (n : ℕ) : pauliGroupSet n = pauliGroup n := by
  ext P
  constructor
  · rintro ⟨c, a, b, rfl⟩
    let p : PBar n := (bitVec a, bitVec b)
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    have ha : toBits p.1 = a := funext fun i => decide_bit_eq (a i)
    have hb : toBits p.2 = b := funext fun i => decide_bit_eq (b i)
    rw [ha, hb] at hd
    let e : Fin 4 := ⟨(c.val + (4 - d.val)) % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨e, p, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four (e.val + d.val)]
    congr 1
    have hmod : (e.val + d.val) % 4 = c.val % 4 := by
      change ((c.val + (4 - d.val)) % 4 + d.val) % 4 = c.val % 4
      omega
    rw [hmod, ← I_pow_mod_four]
  · rintro ⟨c, p, rfl⟩
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, toBits p.1, toBits p.2, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four]

private lemma sigma1_conj (a b : ZMod 2) (y x : Bool) :
    conj (sigma1 a b x y) = sigma1 a b y x := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_conjTranspose {n : ℕ} (p : PBar n) : (pauliW p)ᴴ = pauliW p := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, pauliW, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => sigma1_conj (p.1 i) (p.2 i) (y i) (x i)

private lemma pauliW_ne_zero {n : ℕ} (p : PBar n) : pauliW p ≠ 0 := by
  intro h
  have h0 : pauliW p (toBits p.1) (fun _ => false) = 0 := by rw [h]; rfl
  simp only [pauliW, Matrix.of_apply, toBits] at h0
  have hnz : (∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (decide (p.1 i = 1)) false) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [sigma1_factor]
    simp [Complex.I_ne_zero]
  exact hnz h0

private lemma isCliffordUnitary_one (n : ℕ) : IsCliffordUnitary (1 : Op n) := by
  refine ⟨OneMemClass.one_mem _, fun P hP => ?_⟩
  simpa using hP

private lemma isCliffordUnitary_mul {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

private lemma pauliGroupSet_finite (n : ℕ) : (pauliGroupSet n).Finite := by
  have hsub : pauliGroupSet n ⊆
      Set.range (fun t : Fin 4 × Bits n × Bits n => Complex.I ^ (t.1 : ℕ) • pauliMatrix t.2.1 t.2.2) := by
    rintro P ⟨c, a, b, rfl⟩
    exact ⟨(c, a, b), rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma isCliffordUnitary_star {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (star U) := by
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hstar_unitary : star U ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_star] using hU_mem'
  refine ⟨hstar_unitary, fun Q hQ => ?_⟩
  haveI : Finite (pauliGroupSet n) := (pauliGroupSet_finite n).to_subtype
  let f : pauliGroupSet n → pauliGroupSet n := fun P => ⟨U * P.1 * star U, hU.2 P.1 P.2⟩
  have hinj : Function.Injective f := by
    intro P₁ P₂ h
    have heq : U * P₁.1 * star U = U * P₂.1 * star U := congrArg Subtype.val h
    apply Subtype.ext
    have h1 := congrArg (fun M => star U * M * U) heq
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul] at h1
    simpa only [Matrix.mul_assoc, hU_mem', Matrix.mul_one] using h1
  obtain ⟨P, hP⟩ := Finite.surjective_of_injective hinj ⟨Q, hQ⟩
  have hQeq : U * P.1 * star U = Q := congrArg Subtype.val hP
  have hres : star U * Q * star (star U) = P.1 := by
    rw [← hQeq, star_star]
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU_mem', Matrix.mul_one]
  rw [hres]
  exact P.2

private lemma isSignedPauli_conj {n : ℕ} {U g : Op n}
    (hU : IsCliffordUnitary U) (hg : IsSignedPauli g) :
    IsSignedPauli (Uᴴ * g * U) := by
  obtain ⟨p, hp⟩ := hg
  have hg_mem : g ∈ pauliGroupSet n := by
    rw [pauliGroupSet_eq_pauliGroup]
    rcases hp with rfl | rfl
    · exact ⟨0, p, by simp⟩
    · exact ⟨2, p, by simp [Complex.I_sq]⟩
  have hg_herm : gᴴ = g := by
    rcases hp with rfl | rfl
    · exact pauliW_conjTranspose p
    · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]
  have hstar := isCliffordUnitary_star hU
  have hconj_mem : Uᴴ * g * U ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup]
    simpa [Matrix.star_eq_conjTranspose, star_star] using hstar.2 g hg_mem
  obtain ⟨c, q, hcq⟩ := hconj_mem
  have hconj_herm : (Uᴴ * g * U)ᴴ = Uᴴ * g * U := by
    simp [Matrix.conjTranspose_mul, hg_herm, Matrix.mul_assoc]
  have hphase : conj (Complex.I ^ c.val) = Complex.I ^ c.val := by
    have h1 : conj (Complex.I ^ c.val) • pauliW q = Complex.I ^ c.val • pauliW q := by
      calc conj (Complex.I ^ c.val) • pauliW q
          = (Complex.I ^ c.val • pauliW q)ᴴ := by rw [Matrix.conjTranspose_smul, pauliW_conjTranspose]; rfl
        _ = (Uᴴ * g * U)ᴴ := by rw [← hcq]
        _ = Uᴴ * g * U := hconj_herm
        _ = Complex.I ^ c.val • pauliW q := hcq
    have hne : ∃ y x, pauliW q y x ≠ 0 := by
      by_contra hall; push Not at hall
      exact pauliW_ne_zero q (Matrix.ext hall)
    rcases hne with ⟨y, x, hyx⟩
    have h2 : conj (Complex.I ^ c.val) * pauliW q y x = Complex.I ^ c.val * pauliW q y x := by
      simpa using congrArg (fun M : Op n => M y x) h1
    exact mul_right_cancel₀ hyx h2
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨q, Or.inl (by simpa using hcq)⟩
  | 1, _ =>
    exfalso
    simp only [pow_one, Complex.conj_I] at hphase
    have := congrArg Complex.im hphase; norm_num at this
  | 2, _ => exact ⟨q, Or.inr (by simpa [Complex.I_sq] using hcq)⟩
  | 3, _ =>
    exfalso
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    rw [h3, map_neg, Complex.conj_I, neg_neg] at hphase
    have := congrArg Complex.im hphase; norm_num at this

/-! ### Elementary Clifford gates: `H_gate`, `S_gate`, `fanoutCNOT` -/

private lemma pauliMatrix_mul_exists {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    ∃ s : Fin 4, pauliMatrix a₁ b₁ * pauliMatrix a₂ b₂ =
      Complex.I ^ s.val • pauliMatrix (fun i => xor (a₁ i) (a₂ i)) (fun i => xor (b₁ i) (b₂ i)) := by
  let m := (Finset.univ.filter fun i : Fin n => b₁ i && a₂ i).card
  let s : Fin 4 := if m % 2 = 1 then 2 else 0
  refine ⟨s, ?_⟩
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => xor (a₂ i) (x i))]
  · simp only [↓reduceIte]
    have hcond : (y = fun i => xor (a₁ i) (xor (a₂ i) (x i))) ↔ (y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)) := by
      constructor <;> (intro h; rw [h]; ext i; exact (Bool.xor_assoc _ _ _).symm ▸ rfl)
    by_cases hc : y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)
    · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
      rw [← Finset.prod_mul_distrib]
      have hs : Complex.I ^ s.val = (-1 : ℂ) ^ m := by
        dsimp only [s]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · rw [if_neg (by omega), Fin.val_zero, pow_zero, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
        · rw [if_pos h1, show (2 : Fin 4).val = 2 by rfl, Complex.I_sq, ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
      rw [hs, ← prod_ite_neg_one, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      cases b₁ i <;> cases b₂ i <;> cases a₂ i <;> cases x i <;> norm_num
    · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul, mul_zero]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliW_mul_exists {n : ℕ} (p q : PBar n) :
    ∃ c : Fin 4, pauliW p * pauliW q = Complex.I ^ c.val • pauliW (p + q) := by
  obtain ⟨c₁, hc₁⟩ := pauliW_eq_smul_pauliMatrix p
  obtain ⟨c₂, hc₂⟩ := pauliW_eq_smul_pauliMatrix q
  obtain ⟨s, hs⟩ := pauliMatrix_mul_exists (toBits p.1) (toBits p.2) (toBits q.1) (toBits q.2)
  obtain ⟨c₃, hc₃⟩ := pauliW_eq_smul_pauliMatrix (p + q)
  have h1 : toBits (p + q).1 = fun i => xor (toBits p.1 i) (toBits q.1 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.1 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.1 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  have h2 : toBits (p + q).2 = fun i => xor (toBits p.2 i) (toBits q.2 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.2 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.2 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  rw [h1, h2] at hc₃
  let e : Fin 4 := ⟨(c₁.val + c₂.val + s.val + (4 - c₃.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, hs, hc₃]
  simp only [smul_smul, ← pow_add]
  congr 1
  rw [I_pow_mod_four, I_pow_mod_four (e.val + c₃.val)]
  congr 1; dsimp only [e]; omega

private noncomputable def pauliX {n : ℕ} (mask : Bits n) : Op n :=
  pauliMatrix mask (fun _ => false)

private lemma pauliW_mul_self {n : ℕ} (p : PBar n) : pauliW p * pauliW p = 1 := by
  have h1 : ∀ (a b : ZMod 2) (y x : Bool),
      ∑ z : Bool, sigma1 a b y z * sigma1 a b z x = if y = x then 1 else 0 := by
    intro a b y x
    rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
    cases y <;> cases x <;>
      simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1, Complex.I_sq]
  ext y x
  simp only [Matrix.mul_apply, pauliW, Matrix.of_apply, Matrix.one_apply]
  calc ∑ z : Bits n, (∏ i, sigma1 (p.1 i) (p.2 i) (y i) (z i)) * (∏ i, sigma1 (p.1 i) (p.2 i) (z i) (x i))
      = ∑ z : Bits n, ∏ i, (sigma1 (p.1 i) (p.2 i) (y i) (z i) * sigma1 (p.1 i) (p.2 i) (z i) (x i)) := by
          congr 1; ext z; rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, sigma1 (p.1 i) (p.2 i) (y i) b * sigma1 (p.1 i) (p.2 i) b (x i) := by
          rw [Fintype.prod_sum]
    _ = ∏ i : Fin n, (if y i = x i then (1 : ℂ) else 0) := by
          congr 1; ext i; exact h1 (p.1 i) (p.2 i) (y i) (x i)
    _ = if y = x then 1 else 0 := by
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [if_neg hyx]
            have hex : ∃ i : Fin n, y i ≠ x i := by
              by_contra hall; push Not at hall; exact hyx (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma pauliW_zero_eq_one {n : ℕ} : pauliW (0 : PBar n) = 1 := by
  ext y x; simp only [pauliW, Matrix.of_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  simp_rw [sigma1_factor]
  simp only [zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [prod_ite_eq_zero y x]; simp

private lemma pauliW_zSingle_mulVec {n : ℕ} (j : Fin n) (w : QState n) (x : Bits n) :
    (pauliW (zSingle j) *ᵥ w) x = (if x j then (-1 : ℂ) else 1) * w x := by
  simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, zSingle]
  rw [Finset.sum_eq_single x]
  · simp_rw [sigma1_factor]
    simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false,
      Bool.false_xor, ↓reduceIte]
    rw [Finset.prod_eq_single j]
    · simp only [Pi.single_eq_same, decide_true, Bool.true_and]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro y _ hyx
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hyx (funext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hex
    have h0 : (∏ k : Fin n, sigma1 ((0 : Fin n → ZMod 2) k) ((Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) k) (x k) (y k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [sigma1_factor]; simp [hi]
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ x)).elim

private lemma pauliX_mulVec_zeroState {n : ℕ} (x : Bits n) :
    pauliX x *ᵥ zeroState n = Pi.single x (1 : ℂ) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliX, pauliMatrix, Matrix.of_apply, zeroState,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, mul_one]
    have hx : (fun i => xor (x i) false) = x := funext fun i => Bool.xor_false _
    rw [hx]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, Pi.single_eq_of_ne hyx]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma normSq_unitary_mulVec {n : ℕ} {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (v : QState n) : normSq (U *ᵥ v) = normSq v := by
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hc : ∀ w : QState n, (normSq w : ℂ) = ∑ x : Bits n, star (w x) * w x := by
    intro w; simp only [normSq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [hc, hc]
  calc ∑ x : Bits n, star ((U *ᵥ v) x) * (U *ᵥ v) x
      = ∑ x : Bits n, (∑ y : Bits n, star (U x y) * star (v y)) * (∑ z : Bits n, U x z * v z) := by
          apply Finset.sum_congr rfl; intro x _
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    _ = ∑ y : Bits n, ∑ z : Bits n, star (v y) * ((Uᴴ * U) y z) * v z := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ y : Bits n, star (v y) * v y := by
          apply Finset.sum_congr rfl; intro y _
          rw [hU1, Finset.sum_eq_single y]
          · simp
          · intro z _ hzy; simp [Matrix.one_apply, Ne.symm hzy]
          · intro h; exact (h (Finset.mem_univ y)).elim

private lemma mem_fixedSpace_iff {n : ℕ} (H : Set (Op n)) (w : QState n) :
    w ∈ fixedSpace H ↔ ∀ g ∈ H, g *ᵥ w = w := by
  simp only [fixedSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

set_option maxHeartbeats 600000 in

lemma normSq_nonneg {n : ℕ} (v : QState n) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma signedPauli_herm {n : ℕ} {g : Op n} (hg : IsSignedPauli g) : gᴴ = g := by
  rcases hg with ⟨p, rfl | rfl⟩
  · exact pauliW_conjTranspose p
  · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]

private lemma signedPauli_mul_self {n : ℕ} {g : Op n} (hg : IsSignedPauli g) : g * g = 1 := by
  rcases hg with ⟨p, rfl | rfl⟩
  · exact pauliW_mul_self p
  · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, pauliW_mul_self]

private lemma signedPauli_comm_or_anticomm {n : ℕ} {g h : Op n}
    (hg : IsSignedPauli g) (hh : IsSignedPauli h) :
    g * h = h * g ∨ g * h = -(h * g) := by
  have hW : ∀ p q : PBar n, pauliW p * pauliW q = pauliW q * pauliW p ∨
      pauliW p * pauliW q = -(pauliW q * pauliW p) := by
    intro p q
    obtain ⟨c, hc⟩ := pauliW_mul_exists p q
    have hconj : pauliW q * pauliW p = conj (Complex.I ^ c.val) • pauliW (p + q) := by
      have h1 : (pauliW p * pauliW q)ᴴ = (Complex.I ^ c.val • pauliW (p + q))ᴴ :=
        congrArg Matrix.conjTranspose hc
      rw [Matrix.conjTranspose_mul, pauliW_conjTranspose, pauliW_conjTranspose,
        Matrix.conjTranspose_smul, pauliW_conjTranspose] at h1
      simpa [Complex.star_def] using h1
    fin_cases c
    · left; rw [hc, hconj]; simp
    · right; rw [hc, hconj]; simp
    · left; rw [hc, hconj]; simp
    · right; rw [hc, hconj]
      change Complex.I ^ 3 • pauliW (p + q) = -(conj (Complex.I ^ 3) • pauliW (p + q))
      have hI3 : conj (Complex.I ^ 3) = -(Complex.I ^ 3) := by
        rw [map_pow, Complex.conj_I]; ring
      rw [hI3, neg_smul, neg_neg]
  rcases hg with ⟨p, rfl | rfl⟩ <;> rcases hh with ⟨q, rfl | rfl⟩
  · exact hW p q
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]

private lemma isSignedPauliGroup_finite {n : ℕ} {H : Set (Op n)} (hH : IsSignedPauliGroup H) :
    H.Finite := by
  have hsub : H ⊆ Set.range (@pauliW n) ∪ Set.range (fun p : PBar n => -pauliW p) := by
    intro g hg
    rcases hH.2.2.1 g hg with ⟨p, rfl | rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub

private noncomputable def codeProj {n : ℕ} (H : Set (Op n)) (hH : IsSignedPauliGroup H) : Op n :=
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  ((Hf.card : ℂ)⁻¹) • ∑ g ∈ Hf, g

private lemma codeProj_mul_mem {n : ℕ} {H : Set (Op n)} (hH : IsSignedPauliGroup H)
    {h : Op n} (hh : h ∈ H) :
    h * codeProj H hH = codeProj H hH ∧ codeProj H hH * h = codeProj H hH := by
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  have hsumL : h * ∑ g ∈ Hf, g = ∑ g ∈ Hf, g := by
    rw [Matrix.mul_sum]
    refine Finset.sum_bij (fun g _ => h * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg ⊢
      exact hH.2.1 h hh g hg
    · intro g₁ hg₁ g₂ hg₂ heq
      have hsq := signedPauli_mul_self (hH.2.2.1 h hh)
      have := congrArg (h * ·) heq
      simpa [← Matrix.mul_assoc, hsq] using this
    · intro g hg
      refine ⟨h * g, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset] at hg ⊢
        exact hH.2.1 h hh g hg
      · rw [← Matrix.mul_assoc, signedPauli_mul_self (hH.2.2.1 h hh), Matrix.one_mul]
    · intro g _; rfl
  have hcomm_sum : h * ∑ g ∈ Hf, g = (∑ g ∈ Hf, g) * h := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    exact hH.2.2.2.1 h hh g ((Set.Finite.mem_toFinset _).mp hg)
  constructor
  · unfold codeProj; rw [Matrix.mul_smul, hsumL]
  · unfold codeProj; rw [Matrix.smul_mul, ← hcomm_sum, hsumL]

private lemma codeProj_isOrthProj {n : ℕ} (H : Set (Op n)) (hH : IsSignedPauliGroup H) :
    IsOrthProj (codeProj H hH) (fixedSpace H) := by
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  have hcard_pos : 0 < Hf.card := Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hH.1⟩
  have hcard_ne : (Hf.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  refine ⟨?_, ?_, ?_⟩
  · -- P * P = P
    calc codeProj H hH * codeProj H hH
        = ((Hf.card : ℂ)⁻¹) • ((∑ g ∈ Hf, g) * codeProj H hH) := by
            unfold codeProj; rw [Matrix.smul_mul]
      _ = ((Hf.card : ℂ)⁻¹) • (∑ g ∈ Hf, (g * codeProj H hH)) := by rw [Matrix.sum_mul]
      _ = ((Hf.card : ℂ)⁻¹) • (∑ _g ∈ Hf, codeProj H hH) := by
            congr 1; exact Finset.sum_congr rfl fun g hg =>
              (codeProj_mul_mem hH ((Set.Finite.mem_toFinset _).mp hg)).1
      _ = ((Hf.card : ℂ)⁻¹) • ((Hf.card : ℂ) • codeProj H hH) := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = codeProj H hH := by rw [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  · -- Pᴴ = P
    unfold codeProj
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hinv : star ((Hf.card : ℂ)⁻¹) = (Hf.card : ℂ)⁻¹ := by simp
    rw [hinv]
    congr 1
    exact Finset.sum_congr rfl fun g hg =>
      signedPauli_herm (hH.2.2.1 g ((Set.Finite.mem_toFinset _).mp hg))
  · -- v ∈ fixedSpace H ↔ P *ᵥ v = v
    intro v
    rw [mem_fixedSpace_iff]
    constructor
    · intro hv
      unfold codeProj
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
      have hs : ∑ g ∈ Hf, g *ᵥ v = ∑ _g ∈ Hf, v :=
        Finset.sum_congr rfl fun g hg => hv g ((Set.Finite.mem_toFinset _).mp hg)
      rw [hs, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    · intro hp g hg
      calc g *ᵥ v = g *ᵥ (codeProj H hH *ᵥ v) := by rw [hp]
        _ = (g * codeProj H hH) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = codeProj H hH *ᵥ v := by rw [(codeProj_mul_mem hH hg).1]
        _ = v := hp

private lemma inner_mulVec_left {n : ℕ} (A : Op n) (v w : QState n) :
    inner (A *ᵥ v) w = inner v (Aᴴ *ᵥ w) := by
  unfold inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma inner_smul_right {n : ℕ} (α : ℂ) (v w : QState n) :
    inner v (α • w) = α * inner v w := by
  unfold inner
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma normSq_eq_inner_re {n : ℕ} (v : QState n) :
    normSq v = (inner v v).re := by
  unfold normSq inner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma inner_cauchy_schwarz {n : ℕ} (v w : QState n) :
    ‖inner v w‖ ≤ vnorm v * vnorm w := by
  have h1 : ‖inner v w‖ ^ 2 ≤ normSq v * normSq w := by
    unfold inner normSq
    calc ‖∑ x : Bits n, conj (v x) * w x‖ ^ 2
        ≤ (∑ x : Bits n, ‖conj (v x) * w x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ x : Bits n, ‖v x‖ * ‖w x‖) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, RCLike.norm_conj]
      _ ≤ (∑ x : Bits n, ‖v x‖ ^ 2) * (∑ x : Bits n, ‖w x‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ‖inner v w‖ ≤ Real.sqrt (normSq v * normSq w) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (normSq_nonneg v)] at h2

private lemma vnorm_mulVec_le_opNorm {n : ℕ} (A : Op n) (v : QState n) :
    vnorm (A *ᵥ v) ≤ opNorm A * vnorm v := by
  by_cases hv : vnorm v = 0
  · have hv0 : v = 0 := by
      have hns : normSq v = 0 := by
        have hsq : Real.sqrt (normSq v) ^ 2 = 0 ^ 2 := congrArg (· ^ 2) hv
        rwa [Real.sq_sqrt (normSq_nonneg v), zero_pow (by norm_num)] at hsq
      ext x
      have hle : ‖v x‖ ^ 2 ≤ 0 := by
        rw [← hns]
        exact Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v x)])
    simp [hv0, hv, vnorm, normSq]
  · have hv_pos : 0 < vnorm v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    let u : QState n := ((vnorm v : ℂ)⁻¹) • v
    have hu_norm : vnorm u = 1 := by
      unfold vnorm normSq u
      have hs : ∑ x : Bits n, ‖((vnorm v : ℂ)⁻¹ • v) x‖ ^ 2 = (vnorm v)⁻¹ ^ 2 * normSq v := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv_pos), mul_pow, ← Finset.mul_sum]
        rfl
      rw [hs, show normSq v = vnorm v ^ 2 from (Real.sq_sqrt (normSq_nonneg v)).symm,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hv_pos)), Real.sqrt_one]
    have hbdd : BddAbove ((fun w => vnorm (A *ᵥ w)) '' {w : QState n | vnorm w ≤ 1}) := by
      refine ⟨Real.sqrt (frobSq A), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      apply Real.sqrt_le_sqrt
      unfold normSq frobSq
      have hw1 : normSq w ≤ 1 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
        rwa [Real.sq_sqrt (normSq_nonneg w), one_pow] at hsq
      calc ∑ x, ‖(A *ᵥ w) x‖ ^ 2
          ≤ ∑ x, (∑ y, ‖A x y‖ ^ 2) * normSq w := Finset.sum_le_sum fun x _ => by
            calc ‖(A *ᵥ w) x‖ ^ 2 = ‖∑ y, A x y * w y‖ ^ 2 := rfl
              _ ≤ (∑ y, ‖A x y‖ * ‖w y‖) ^ 2 := by
                  have := norm_sum_le (Finset.univ : Finset (Bits n)) (fun y => A x y * w y)
                  simp_rw [norm_mul] at this
                  exact pow_le_pow_left₀ (norm_nonneg _) this 2
              _ ≤ (∑ y, ‖A x y‖ ^ 2) * (∑ y, ‖w y‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = (∑ y, ‖A x y‖ ^ 2) * normSq w := rfl
        _ = (∑ x, ∑ y, ‖A x y‖ ^ 2) * normSq w := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ x, ∑ y, ‖A x y‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hw1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ x, ∑ y, ‖A x y‖ ^ 2 := mul_one _
    have hAu : vnorm (A *ᵥ u) ≤ opNorm A :=
      le_csSup hbdd ⟨u, le_of_eq hu_norm, rfl⟩
    have hscale : vnorm (A *ᵥ u) = (vnorm v)⁻¹ * vnorm (A *ᵥ v) := by
      have hs : normSq (A *ᵥ u) = (vnorm v)⁻¹ ^ 2 * normSq (A *ᵥ v) := by
        unfold normSq u
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv_pos), mul_pow, ← Finset.mul_sum]
      change Real.sqrt (normSq (A *ᵥ u)) = (vnorm v)⁻¹ * Real.sqrt (normSq (A *ᵥ v))
      rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hv_pos))]
    rw [hscale] at hAu
    calc vnorm (A *ᵥ v) = vnorm v * ((vnorm v)⁻¹ * vnorm (A *ᵥ v)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul]
      _ ≤ vnorm v * opNorm A := mul_le_mul_of_nonneg_left hAu (le_of_lt hv_pos)
      _ = opNorm A * vnorm v := mul_comm _ _

private lemma inner_finset_sum_left {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → QState n) (w : QState n) :
    inner (∑ a ∈ S, f a) w = ∑ a ∈ S, inner (f a) w := by
  unfold inner
  simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma inner_finset_sum_right {n : ℕ} {ι : Type*} (S : Finset ι) (v : QState n) (f : ι → QState n) :
    inner v (∑ a ∈ S, f a) = ∑ a ∈ S, inner v (f a) := by
  unfold inner
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma firstHalf_append {n : ℕ} (x y : Bits n) :
    firstHalf (Fin.append x y) = x := by
  ext i; simp only [firstHalf, Fin.append_left]

private lemma secondHalf_append {n : ℕ} (x y : Bits n) :
    secondHalf (Fin.append x y) = y := by
  ext i; simp only [secondHalf, Fin.append_right]

private lemma append_firstHalf_secondHalf {n : ℕ} (w : Bits (n + n)) :
    Fin.append (firstHalf w) (secondHalf w) = w := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [firstHalf, Fin.append_left]
  · simp only [secondHalf, Fin.append_right]

private def bitsAddEquiv (n : ℕ) : Bits (n + n) ≃ Bits n × Bits n where
  toFun w := (firstHalf w, secondHalf w)
  invFun p := Fin.append p.1 p.2
  left_inv w := append_firstHalf_secondHalf w
  right_inv p := Prod.ext (firstHalf_append p.1 p.2) (secondHalf_append p.1 p.2)

private lemma sum_bits_add {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Bits (n + n) → α) :
    ∑ w : Bits (n + n), f w = ∑ x : Bits n, ∑ y : Bits n, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (bitsAddEquiv n) f (fun p => f (Fin.append p.1 p.2))
    (fun w => by simp [bitsAddEquiv, append_firstHalf_secondHalf])

private lemma filter_card_add {n : ℕ} (p : Bits (n + n)) :
    (Finset.univ.filter fun i : Fin (n + n) => p i).card =
      (Finset.univ.filter fun i : Fin n => firstHalf p i).card +
      (Finset.univ.filter fun i : Fin n => secondHalf p i).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  simp only [firstHalf, secondHalf]
  exact Fin.sum_univ_add (fun i : Fin (n + n) => if p i then 1 else 0)

private lemma neg_one_pow_filter_card {n : ℕ} (p : Bits n) :
    (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => p i).card =
      ∏ i : Fin n, if p i then (-1 : ℂ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sqrt2n_pos (n : ℕ) : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity

private lemma sqrt2n_ne_zero (n : ℕ) : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt2n_pos n))

private lemma cutMatrix_choi {n : ℕ} (A : Op n) :
    cutMatrix (choi A) = ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) • A := by
  ext x y
  simp [cutMatrix, choi, firstHalf_append, secondHalf_append, div_eq_inv_mul]

private lemma choi_cutMatrix {n : ℕ} (w : QState (n + n)) :
    choi ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) • cutMatrix w) = w := by
  ext z
  have hne := sqrt2n_ne_zero n
  simp [choi, cutMatrix, append_firstHalf_secondHalf, mul_div_cancel_left₀ _ hne]

private lemma choi_smul {n : ℕ} (c : ℂ) (A : Op n) : choi (c • A) = c • choi A := by
  ext z; simp [choi, mul_div_assoc]

private lemma choi_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op n) :
    choi (∑ j ∈ s, f j) = ∑ j ∈ s, choi (f j) := by
  ext z
  simp only [choi, Matrix.sum_apply, Finset.sum_apply, Finset.sum_div]

private def kronOp {n : ℕ} (A B : Op n) : Op (n + n) :=
  Matrix.of fun y x => A (firstHalf y) (firstHalf x) * B (secondHalf y) (secondHalf x)

private lemma kronOp_mulVec_choi {n : ℕ} (A B C : Op n) :
    kronOp A B *ᵥ choi C = choi (A * C * Bᵀ) := by
  ext w
  simp only [Matrix.mulVec, dotProduct, kronOp, Matrix.of_apply, choi]
  rw [sum_bits_add]
  simp_rw [firstHalf_append, secondHalf_append]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => by ring

/-! ### Pauli matrix algebra -/

private lemma pauliMatrix_eq_kron {n : ℕ} (a b : Bits (n + n)) :
    pauliMatrix a b =
      kronOp (pauliMatrix (firstHalf a) (firstHalf b))
        (pauliMatrix (secondHalf a) (secondHalf b)) := by
  ext y x
  simp only [pauliMatrix, kronOp, Matrix.of_apply]
  have hiff :
      (y = fun i => xor (a i) (x i)) ↔
        (firstHalf y = fun i => xor (firstHalf a i) (firstHalf x i)) ∧
        (secondHalf y = fun i => xor (secondHalf a i) (secondHalf x i)) := by
    constructor
    · intro h; subst h; constructor <;> ext i <;> rfl
    · rintro ⟨h1, h2⟩
      rw [← append_firstHalf_secondHalf y]
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [firstHalf, Fin.append_left] using congrFun h1 j
      · simpa only [secondHalf, Fin.append_right] using congrFun h2 j
  by_cases hy : y = fun i => xor (a i) (x i)
  · rcases hiff.mp hy with ⟨h1, h2⟩
    rw [if_pos hy, if_pos h1, if_pos h2]
    have hcard : (Finset.univ.filter fun i : Fin (n + n) => b i && x i).card =
        (Finset.univ.filter fun i : Fin n => firstHalf b i && firstHalf x i).card +
        (Finset.univ.filter fun i : Fin n => secondHalf b i && secondHalf x i).card :=
      filter_card_add (fun i => b i && x i)
    rw [hcard, pow_add]
  · rw [if_neg hy]
    have hnot : ¬ (firstHalf y = fun i => xor (firstHalf a i) (firstHalf x i)) ∨
        ¬ (secondHalf y = fun i => xor (secondHalf a i) (secondHalf x i)) := by
      by_contra hall; push Not at hall; exact hy (hiff.mpr hall)
    rcases hnot with h1 | h2
    · simp [if_neg h1]
    · simp [if_neg h2]

private lemma pauliMatrix_transpose {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᵀ =
      (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && a i).card • pauliMatrix a b := by
  ext y x
  simp only [Matrix.transpose_apply, pauliMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hiff : (x = fun i => xor (a i) (y i)) ↔ (y = fun i => xor (a i) (x i)) := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
      revert hi <;> cases a i <;> cases x i <;> cases y i <;> decide
  by_cases hy : y = fun i => xor (a i) (x i)
  · rw [if_pos (hiff.mpr hy), if_pos hy]
    rw [neg_one_pow_filter_card, neg_one_pow_filter_card, neg_one_pow_filter_card,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := congrFun hy i
    rw [hi]
    cases a i <;> cases b i <;> cases x i <;> norm_num
  · rw [if_neg (mt hiff.mp hy), if_neg hy, mul_zero]

private lemma pauliMatrix_conjTranspose {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᴴ = (pauliMatrix a b)ᵀ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, pauliMatrix, Matrix.of_apply]
  split_ifs <;> simp

private lemma pauliMatrix_mul_self {n : ℕ} (a b : Bits n) :
    pauliMatrix a b * pauliMatrix a b =
      (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && a i).card • (1 : Op n) := by
  ext y x
  simp only [Matrix.mul_apply, pauliMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (fun i => xor (a i) (x i))]
  · simp only [↓reduceIte]
    have hiff : (y = fun i => xor (a i) (xor (a i) (x i))) ↔ y = x := by
      have hxx : (fun i => xor (a i) (xor (a i) (x i))) = x := by
        ext i; cases a i <;> cases x i <;> rfl
      rw [hxx]
    by_cases hyx : y = x
    · rw [if_pos (hiff.mpr hyx), if_pos hyx, mul_one]
      rw [neg_one_pow_filter_card, neg_one_pow_filter_card, neg_one_pow_filter_card,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases a i <;> cases b i <;> cases x i <;> norm_num
    · rw [if_neg (mt hiff.mp hyx), if_neg hyx, zero_mul, mul_zero]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliMatrix_transpose_mul_self {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᵀ * pauliMatrix a b = 1 := by
  rw [pauliMatrix_transpose, Matrix.smul_mul, pauliMatrix_mul_self, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

private lemma I_pow_smul_mem_pauliGroupSet {n : ℕ} (k : ℕ) {P : Op n}
    (hP : P ∈ pauliGroupSet n) : Complex.I ^ k • P ∈ pauliGroupSet n := by
  rcases hP with ⟨c, a, b, rfl⟩
  refine ⟨⟨(k + c.val) % 4, Nat.mod_lt _ (by omega)⟩, a, b, ?_⟩
  rw [smul_smul, ← pow_add]
  congr 1
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv := Nat.div_add_mod (k + c.val) 4
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma neg_one_pow_smul_mem_pauliGroupSet {n : ℕ} (k : ℕ) {P : Op n}
    (hP : P ∈ pauliGroupSet n) : (-1 : ℂ) ^ k • P ∈ pauliGroupSet n := by
  have h : (-1 : ℂ) ^ k = Complex.I ^ (2 * k) := by
    rw [pow_mul, Complex.I_sq]
  rw [h]
  exact I_pow_smul_mem_pauliGroupSet (2 * k) hP

private theorem pauliMatrix_mem {n : ℕ} (a b : Bits n) : pauliMatrix a b ∈ pauliGroupSet n :=
  ⟨0, a, b, by simp⟩

private theorem pauli_mul_mem {n : ℕ} {U V : Op n} (hU : U ∈ pauliGroupSet n)
    (hV : V ∈ pauliGroupSet n) : U * V ∈ pauliGroupSet n := by
  rcases hU with ⟨c, a, b, rfl⟩
  rcases hV with ⟨d, e, f, rfl⟩
  obtain ⟨q, hq⟩ := pauliMatrix_mul_exists a b e f
  rw [Matrix.smul_mul, Matrix.mul_smul, hq]
  exact I_pow_smul_mem_pauliGroupSet c.val (I_pow_smul_mem_pauliGroupSet d.val
    (I_pow_smul_mem_pauliGroupSet q.val (pauliMatrix_mem _ _)))

private theorem pauliMatrix_clifford {n : ℕ} (a b : Bits n) :
    IsCliffordUnitary (pauliMatrix a b) := by
  have hu : star (pauliMatrix a b) * pauliMatrix a b = 1 := by
    rw [Matrix.star_eq_conjTranspose, pauliMatrix_conjTranspose, pauliMatrix_transpose_mul_self]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr hu, fun P hP => ?_⟩
  have ht : star (pauliMatrix a b) ∈ pauliGroupSet n := by
    rw [Matrix.star_eq_conjTranspose, pauliMatrix_conjTranspose, pauliMatrix_transpose]
    exact neg_one_pow_smul_mem_pauliGroupSet _ (pauliMatrix_mem _ _)
  exact pauli_mul_mem (pauli_mul_mem (pauliMatrix_mem a b) hP) ht

private theorem phase_clifford {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U)
    {c : ℂ} (hc : ‖c‖ = 1) : IsCliffordUnitary (c • U) := by
  have hcu : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hconj (P : Op n) : (c • U) * P * star (c • U) = U * P * star U := by
    rw [star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcu, one_smul]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun P hP => by rw [hconj]; exact hU.2 P hP⟩
  have h := hconj 1
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp hU.1] at h
  exact h

private theorem pauliW_clifford {n : ℕ} (p : PBar n) : IsCliffordUnitary (pauliW p) := by
  obtain ⟨c, h⟩ := pauliW_eq_smul_pauliMatrix p
  rw [h]
  exact phase_clifford (pauliMatrix_clifford _ _) (by simp [norm_pow])

private theorem pauli_act_on_maxEnt {n : ℕ} {g : Op (n+n)} (hg : IsSignedPauli g)
    {v : QState (n+n)} (hv : IsMaxEntStab v) : IsMaxEntStab (g *ᵥ v) := by
  have hg' : g ∈ pauliGroupSet (n+n) := by
    rw [pauliGroupSet_eq_pauliGroup]
    obtain ⟨p, rfl | rfl⟩ := hg
    · exact ⟨0, p, by simp⟩
    · exact ⟨2, p, by simp [Complex.I_sq]⟩
  obtain ⟨C, hC, rfl⟩ := (section_4_1_eq_4_3 n).1 _ |>.mp hv
  obtain ⟨c, a, b, rfl⟩ := hg'
  rw [Matrix.smul_mulVec, pauliMatrix_eq_kron, kronOp_mulVec_choi, ← choi_smul]
  apply ((section_4_1_eq_4_3 n).1 _).mpr
  refine ⟨_, phase_clifford (isCliffordUnitary_mul (isCliffordUnitary_mul (pauliMatrix_clifford _ _) hC) ?_)
    (by simp [norm_pow]), rfl⟩
  rw [← pauliMatrix_conjTranspose, ← Matrix.star_eq_conjTranspose]
  exact isCliffordUnitary_star (pauliMatrix_clifford _ _)

private theorem pauliW_linearIndependent (n : ℕ) : LinearIndependent ℂ (@pauliW n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  have hp := congrArg (fun A : Op n => (pauliW p * A).trace) ha
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul, (lemma_2_2 n).1] at hp
  have hterm : ∀ q : PBar n, a q * (if p = q then (2 : ℂ) ^ n else 0) =
      if q = p then a p * (2 : ℂ) ^ n else 0 := by
    intro q
    by_cases h : q = p
    · simp [h]
    · simp [h, Ne.symm h]
  simp [hterm] at hp
  exact hp

private theorem exists_clifford_decomp {n : ℕ} (A : Op n) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (C : Fin m → Op n),
      (∀ i, IsCliffordUnitary (C i)) ∧ A = ∑ i, c i • C i := by
  classical
  have hCard : Fintype.card (PBar n) = Module.finrank ℂ (Op n) := by
    simp [Fintype.card_fun, Module.finrank_matrix, pow_add, pow_mul]
  let b := basisOfLinearIndependentOfCardEqFinrank' (@pauliW n) (pauliW_linearIndependent n) hCard
  let e := Fintype.equivFin (PBar n)
  refine ⟨_, (fun j => b.repr A (e.symm j)), (fun j => pauliW (e.symm j)),
    (fun j => pauliW_clifford _), ?_⟩
  calc A = ∑ p : PBar n, b.repr A p • pauliW p := by
        simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using (b.sum_repr A).symm
    _ = _ := Fintype.sum_equiv e _ _ (by intro p; simp)

private theorem normSq_choi {n : ℕ} (A : Op n) : normSq (choi A) = ((2 : ℝ)^n)⁻¹ * frobSq A := by
  unfold normSq frobSq
  rw [sum_bits_add]
  simp_rw [choi, firstHalf_append, secondHalf_append, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)^n),
    div_eq_mul_inv, mul_comm _ (((2 : ℝ)^n)⁻¹), ← Finset.mul_sum]

private theorem lamM_set_nonempty {n : ℕ} (v : QState (n + n)) :
    {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState (n + n)),
      (∀ j, IsMaxEntStab (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}.Nonempty := by
  obtain ⟨m, c, C, hC, heq⟩ := exists_clifford_decomp ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) • cutMatrix v)
  refine ⟨∑ j, ‖c j‖, m, c, fun j => choi (C j), ?_, ?_, rfl⟩
  · intro j; exact ((section_4_1_eq_4_3 n).1 _).mpr ⟨C j, hC j, rfl⟩
  · rw [← choi_cutMatrix v, heq, choi_sum]
    simp_rw [choi_smul]

private lemma lamM_set_bddBelow {n : ℕ} (v : QState (n + n)) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState (n + n)),
      (∀ j, IsMaxEntStab (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} :=
  ⟨0, by rintro r ⟨m, c, s, _, _, rfl⟩; exact Finset.sum_nonneg fun j _ => norm_nonneg (c j)⟩

private lemma lamM_nonneg {n : ℕ} (v : QState (n + n)) : 0 ≤ lamM v :=
  Real.sInf_nonneg fun r ⟨m, c, s, _, _, hr⟩ => hr ▸ Finset.sum_nonneg fun j _ => norm_nonneg (c j)

private lemma lamM_zero {n : ℕ} : lamM (0 : QState (n + n)) = 0 := by
  apply le_antisymm _ (lamM_nonneg 0)
  exact csInf_le (lamM_set_bddBelow 0) ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simp⟩

private lemma lamM_add_le {n : ℕ} (u v : QState (n + n)) : lamM (u + v) ≤ lamM u + lamM v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r₁, ⟨m₁, c₁, s₁, hs₁, hu, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt (lamM_set_nonempty u) (by linarith : lamM u < lamM u + ε / 2)
  obtain ⟨r₂, ⟨m₂, c₂, s₂, hs₂, hv, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt (lamM_set_nonempty v) (by linarith : lamM v < lamM v + ε / 2)
  let c : Fin (m₁ + m₂) → ℂ := Fin.addCases c₁ c₂
  let s : Fin (m₁ + m₂) → QState (n + n) := Fin.addCases s₁ s₂
  have hmem : (∑ j : Fin (m₁ + m₂), ‖c j‖) ∈
      {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState (n + n)),
        (∀ j, IsMaxEntStab (s j)) ∧ u + v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} := by
    refine ⟨m₁ + m₂, c, s, ?_, ?_, rfl⟩
    · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [s] using hs₁ i
      · simpa [s] using hs₂ i
    · rw [Fin.sum_univ_add, hu, hv]; simp [c, s]
  have hle : lamM (u + v) ≤ ∑ j : Fin (m₁ + m₂), ‖c j‖ := csInf_le (lamM_set_bddBelow (u + v)) hmem
  have hsum : (∑ j : Fin (m₁ + m₂), ‖c j‖) = (∑ j, ‖c₁ j‖) + (∑ j, ‖c₂ j‖) := by
    rw [Fin.sum_univ_add]; simp [c]
  linarith

private lemma lamM_smul_le {n : ℕ} (α : ℂ) (v : QState (n + n)) : lamM (α • v) ≤ ‖α‖ * lamM v := by
  by_cases hα : α = 0
  · subst hα; simp [lamM_zero]
  · have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, ⟨m, c, s, hs, hv, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (lamM_set_nonempty v) (by
        have : 0 < ε / ‖α‖ := div_pos hε hαp
        linarith : lamM v < lamM v + ε / ‖α‖)
    have hmem : (∑ j : Fin m, ‖α * c j‖) ∈
        {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState (n + n)),
          (∀ j, IsMaxEntStab (s j)) ∧ α • v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} := by
      refine ⟨m, fun j => α * c j, s, hs, ?_, rfl⟩
      rw [hv, Finset.smul_sum]; apply Finset.sum_congr rfl; intro j _; rw [mul_smul]
    have hle : lamM (α • v) ≤ ∑ j : Fin m, ‖α * c j‖ := csInf_le (lamM_set_bddBelow (α • v)) hmem
    have hsum : (∑ j : Fin m, ‖α * c j‖) = ‖α‖ * ∑ j : Fin m, ‖c j‖ := by
      simp_rw [norm_mul, ← Finset.mul_sum]
    have hmul : ‖α‖ * (∑ j : Fin m, ‖c j‖) < ‖α‖ * (lamM v + ε / ‖α‖) :=
      mul_lt_mul_of_pos_left hr hαp
    have hsimp : ‖α‖ * (lamM v + ε / ‖α‖) = ‖α‖ * lamM v + ε := by
      field_simp [ne_of_gt hαp]
    linarith

private lemma lamM_finset_sum_le {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → QState (n + n)) :
    lamM (∑ i ∈ S, f i) ≤ ∑ i ∈ S, lamM (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lamM_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lamM_add_le _ _).trans (add_le_add (le_refl _) ih)

private theorem normSq_smul {m : ℕ} (c : ℂ) (v : QState m) :
    normSq (c • v) = ‖c‖ ^ 2 * normSq v := by
  unfold normSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem normSq_zeroState (m : ℕ) : normSq (zeroState m) = 1 := by
  classical
  unfold normSq zeroState
  simp only [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0)]
  simp

private theorem normSq_stabilizer {m : ℕ} {v : QState m} (hv : IsStabilizerState v) :
    normSq v = 1 := by
  obtain ⟨U, hU, rfl⟩ := hv
  rw [normSq_unitary_mulVec hU.1, normSq_zeroState]

private theorem normSq_proj_eq_inner {m : ℕ} {Q : Op m} (hQ2 : Q * Q = Q)
    (hQH : Qᴴ = Q) (v : QState m) : normSq (Q *ᵥ v) = (inner v (Q *ᵥ v)).re := by
  rw [normSq_eq_inner_re, inner_mulVec_left, hQH, Matrix.mulVec_mulVec, hQ2]

private theorem inner_sub_right {m : ℕ} (v w x : QState m) :
    inner v (w - x) = inner v w - inner v x := by
  simp [inner, mul_sub, Finset.sum_sub_distrib]

private theorem half_smul_inner_re {m : ℕ} (v w : QState m) :
    (inner v ((1 / 2 : ℂ) • w)).re = (inner v w).re / 2 := by
  rw [inner_smul_right, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

private theorem pauliProj_proj {m : ℕ} {g : Op m} (hg : IsSignedPauli g) :
    pauliProj g * pauliProj g = pauliProj g ∧ (pauliProj g)ᴴ = pauliProj g := by
  constructor
  · unfold pauliProj
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, signedPauli_mul_self hg]
    rw [show (1 : Op m) - g - (g - 1) = (2 : ℂ) • (1 - g) by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring, smul_smul]
    norm_num
  · simp [pauliProj, Matrix.conjTranspose_smul, signedPauli_herm hg]

private theorem lamM_pauli_act_le {n : ℕ} {g : Op (n + n)} (hg : IsSignedPauli g)
    (v : QState (n + n)) : lamM (g *ᵥ v) ≤ lamM v := by
  apply le_csInf (lamM_set_nonempty v)
  rintro r ⟨m, c, s, hs, heq, rfl⟩
  refine csInf_le (lamM_set_bddBelow _) ⟨m, c, fun j => g *ᵥ s j,
    fun j => pauli_act_on_maxEnt hg (hs j), ?_, rfl⟩
  rw [heq, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]

private theorem lamM_pauliProj_le {n : ℕ} {g : Op (n + n)} (hg : IsSignedPauli g)
    (v : QState (n + n)) : lamM (pauliProj g *ᵥ v) ≤ lamM v := by
  rw [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hn : lamM (-(g *ᵥ v)) ≤ lamM (g *ᵥ v) := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using lamM_smul_le (-1 : ℂ) (g *ᵥ v)
  have htri := lamM_add_le v (-(g *ᵥ v))
  have hscale := lamM_smul_le (1 / 2 : ℂ) (v - g *ᵥ v)
  rw [norm_div, norm_one, Complex.norm_two] at hscale
  rw [← sub_eq_add_neg] at htri
  linarith [lamM_pauli_act_le hg v]

private theorem pauliMatrix_apply_zeroState {m : ℕ} (a b : Bits m) :
    pauliMatrix a b *ᵥ zeroState m = Pi.single a 1 := by
  ext y
  simp only [Matrix.mulVec, dotProduct, zeroState]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [pauliMatrix, Pi.single_apply]
  · intro x _ hx; simp [hx]
  · simp

private theorem pauliW_apply_zeroState {m : ℕ} (p : PBar m) :
    ∃ c : Fin 4, pauliW p *ᵥ zeroState m = Complex.I ^ c.val • Pi.single (toBits p.1) 1 := by
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  exact ⟨c, by rw [hc, Matrix.smul_mulVec, pauliMatrix_apply_zeroState]⟩

private theorem stabilizer_pauli_inner {m : ℕ} {g : Op m} (hg : IsSignedPauli g)
    {v : QState m} (hv : IsStabilizerState v) :
    (inner v (g *ᵥ v)).re = 0 ∨ (inner v (g *ᵥ v)).re = 1 ∨ (inner v (g *ᵥ v)).re = -1 := by
  obtain ⟨U, hU, rfl⟩ := hv
  rw [inner_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hz (x : QState m) : inner (zeroState m) x = x (fun _ => false) := by
    unfold inner zeroState
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  rw [hz]
  obtain ⟨p, hp⟩ := isSignedPauli_conj hU hg
  obtain ⟨c, hc⟩ := pauliW_apply_zeroState p
  rcases hp with hp | hp
  · rw [hp, hc]
    by_cases h : (fun _ : Fin m => false) = toBits p.1
    · fin_cases c <;> norm_num [Pi.single_apply, h, pow_succ, Complex.I_sq]
    · simp [Pi.single_apply, h]
  · rw [hp, Matrix.neg_mulVec, hc]
    by_cases h : (fun _ : Fin m => false) = toBits p.1
    · fin_cases c <;> norm_num [Pi.single_apply, h, pow_succ, Complex.I_sq]
    · simp [Pi.single_apply, h]

private theorem lamM_stabilizer_postselection {n : ℕ} {g : Op (n + n)} (hg : IsSignedPauli g)
    {v : QState (n + n)} (hv : IsStabilizerState v) {a : ℕ}
    (ha : lamM v ^ 2 ≤ (2 : ℝ) ^ a) :
    pauliProj g *ᵥ v = 0 ∨ ∃ (coef : ℂ) (s : QState (n + n)), IsStabilizerState s ∧
      pauliProj g *ᵥ v = coef • s ∧ lamM s ^ 2 ≤ (2 : ℝ) ^ (a + 1) := by
  rcases lemma_2_9 g hg v hv with hzero | ⟨coef, s, hs, heq, _⟩
  · exact Or.inl hzero
  by_cases hcoef : coef = 0
  · exact Or.inl (by simp [heq, hcoef])
  right
  have hnorm : normSq (pauliProj g *ᵥ v) = (1 - (inner v (g *ᵥ v)).re) / 2 := by
    rw [normSq_proj_eq_inner (pauliProj_proj hg).1 (pauliProj_proj hg).2, pauliProj,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, half_smul_inner_re,
      inner_sub_right, Complex.sub_re, ← normSq_eq_inner_re, normSq_stabilizer hv]
  rw [heq, normSq_smul, normSq_stabilizer hs, mul_one] at hnorm
  have hcoefsq : 1 / 2 ≤ ‖coef‖ ^ 2 := by
    have hpos : 0 < ‖coef‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcoef)
    rcases stabilizer_pauli_inner hg hv with h | h | h <;> linarith
  have hc : lamM s ≤ ‖coef‖⁻¹ * lamM v := by
    have hrepr : s = coef⁻¹ • (pauliProj g *ᵥ v) := by rw [heq, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    conv_lhs => rw [hrepr]
    exact (lamM_smul_le _ _).trans (by rw [norm_inv]; gcongr; exact lamM_pauliProj_le hg v)
  refine ⟨coef, s, hs, heq, ?_⟩
  have hinv : (‖coef‖⁻¹) ^ 2 ≤ 2 := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos (norm_pos_iff.mpr hcoef))]
    linarith
  calc
    lamM s ^ 2 ≤ (‖coef‖⁻¹ * lamM v) ^ 2 := pow_le_pow_left₀ (lamM_nonneg s) hc 2
    _ ≤ 2 * (2 : ℝ) ^ a := by rw [mul_pow]; gcongr
    _ = (2 : ℝ) ^ (a + 1) := by rw [pow_succ, mul_comm]

private theorem lamM_isMaxEnt_le_one {n : ℕ} {v : QState (n + n)} (h : IsMaxEntStab v) : lamM v ≤ 1 := by
  refine csInf_le (lamM_set_bddBelow v) ⟨1, fun _ => 1, fun _ => v, fun _ => h, ?_, ?_⟩ <;> simp

private theorem pauliW_X {m : ℕ} (x : Bits m) : pauliW (bitVec x, 0) = pauliX x := by
  ext y z
  simp only [pauliW, pauliX, pauliMatrix, Matrix.of_apply, Pi.zero_apply]
  have hb (i : Fin m) : decide (bitVec x i = 1) = x i := decide_bit_eq (x i)
  simp_rw [sigma1_factor, zmod2_val_0, mul_zero, pow_zero, one_mul, zmod2_0_ne_1, decide_false,
    Bool.false_and, Bool.false_eq_true, ite_false, hb]
  rw [prod_ite_eq_zero y (fun i => xor (x i) (z i))]
  split_ifs <;> simp

private theorem diagPauli_apply {m : ℕ} (z : Fin m → ZMod 2) (v : QState m) (x : Bits m) :
    (pauliW (0, z) *ᵥ v) x =
      (∏ i, (if toBits z i && x i then (-1 : ℂ) else 1)) * v x := by
  classical
  simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, Pi.zero_apply]
  have hb (i : Fin m) : decide (z i = 1) = toBits z i := rfl
  simp_rw [sigma1_factor, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false,
    Bool.false_xor, hb, prod_ite_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private theorem signedPauli_of_fixes_zeroState {m : ℕ} {g : Op m} (hg : IsSignedPauli g)
    (hfix : g *ᵥ zeroState m = zeroState m) : ∃ z : Fin m → ZMod 2, g = pauliW (0, z) := by
  obtain ⟨p, hp⟩ := hg
  have hfirst : toBits p.1 = (fun _ => false) := by
    obtain ⟨c, hc⟩ := pauliW_apply_zeroState p
    by_contra hne
    have h := congrFun hfix (fun _ => false)
    rcases hp with heq | heq <;> rw [heq] at h
    · simp [hc, zeroState, Pi.single_apply, Ne.symm hne] at h
    · simp [Matrix.neg_mulVec, hc, zeroState, Pi.single_apply, Ne.symm hne] at h
  have hp0 : p.1 = 0 := by
    ext i
    have h := congrArg bit (congrFun hfirst i)
    change bit (decide (p.1 i = 1)) = bit false at h
    rw [bit_decide_eq] at h
    exact h
  have hpeq : p = (0, p.2) := Prod.ext hp0 rfl
  rcases hp with heq | heq
  · exact ⟨p.2, heq.trans (congrArg pauliW hpeq)⟩
  · have h := congrFun hfix (fun _ => false)
    rw [heq, hpeq, Matrix.neg_mulVec, Pi.neg_apply, diagPauli_apply] at h
    simp [zeroState] at h
    norm_num at h

private theorem lamM_code_bound {n : ℕ} (C : Submodule ℂ (QState (n + n))) (hC : IsStabilizerCode C)
    (s : QState (n + n)) (hs : IsStabilizerState s) (hsC : s ∈ C) (a : ℕ)
    (ha : lamM s ^ 2 ≤ (2 : ℝ) ^ a) (v : QState (n + n)) (hv : v ∈ C) :
    lamM v ^ 2 ≤ (2 : ℝ) ^ a * (Module.finrank ℂ C : ℝ) * normSq v := by
  classical
  obtain ⟨H, hH, rfl⟩ := hC
  obtain ⟨U, hU, rfl⟩ := hs
  have hU1 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hUc : IsCliffordUnitary Uᴴ := by rw [← Matrix.star_eq_conjTranspose]; exact isCliffordUnitary_star hU
  have hinv (w : QState (n+n)) : U *ᵥ (Uᴴ *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hshift (g : Op (n+n)) (w : QState (n+n)) :
      Uᴴ *ᵥ (g *ᵥ w) = (Uᴴ * g * U) *ᵥ (Uᴴ *ᵥ w) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU2, Matrix.mul_one]
  have hdiag : ∀ g ∈ H, ∃ z : Fin (n+n) → ZMod 2, Uᴴ * g * U = pauliW (0, z) := by
    intro g hg
    apply signedPauli_of_fixes_zeroState (isSignedPauli_conj hU (hH.2.2.1 g hg))
    have hfix := (mem_fixedSpace_iff _ _).mp hsC g hg
    show (Uᴴ * g * U) *ᵥ zeroState (n+n) = zeroState (n+n)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix,
      Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  let d : (g : H) → Fin (n+n) → ZMod 2 := fun g => Classical.choose (hdiag g.1 g.2)
  have hd (g : H) : Uᴴ * g.1 * U = pauliW (0, d g) := Classical.choose_spec (hdiag g.1 g.2)
  let B : Finset (Bits (n+n)) := Finset.univ.filter fun x =>
    ∀ g : H, (∏ i, (if toBits (d g) i && x i then (-1 : ℂ) else 1)) = 1
  have hmem_iff : ∀ w : QState (n+n), w ∈ fixedSpace H ↔
      ∀ x : Bits (n+n), x ∉ B → (Uᴴ *ᵥ w) x = 0 := by
    intro w
    rw [mem_fixedSpace_iff]
    constructor
    · intro hw x hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hx
      obtain ⟨g, hg⟩ := hx
      have h := congrFun (congrArg (Uᴴ *ᵥ ·) (hw g.1 g.2)) x
      rw [hshift, hd, diagPauli_apply] at h
      exact (mul_eq_zero.mp (show (_ - 1) * (Uᴴ *ᵥ w) x = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hg)
    · intro h g hg
      apply (Function.LeftInverse.injective hinv)
      rw [hshift, hd ⟨g, hg⟩]
      ext x
      rw [diagPauli_apply]
      by_cases hx : x ∈ B
      · have hχ := (Finset.mem_filter.mp hx).2 ⟨g, hg⟩
        rw [hχ, one_mul]
      · simp [h x hx]
  let sVec : Bits (n+n) → QState (n+n) := fun x => U *ᵥ Pi.single x (1 : ℂ)
  have hs_cost (x : Bits (n+n)) : lamM (sVec x) ^ 2 ≤ (2 : ℝ) ^ a := by
    let g := U * pauliX x * Uᴴ
    have hg : IsSignedPauli g := by
      have hX : IsSignedPauli (pauliX x) := ⟨(bitVec x, 0), Or.inl (pauliW_X x).symm⟩
      simpa [g] using isSignedPauli_conj hUc hX
    have hact : g *ᵥ (U *ᵥ zeroState (n+n)) = sVec x := by
      dsimp only [g, sVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (zeroState (n+n)) Uᴴ U,
        hU1, Matrix.one_mulVec, pauliX_mulVec_zeroState]
    rw [← hact]
    exact (pow_le_pow_left₀ (lamM_nonneg _) (lamM_pauli_act_le hg _) 2).trans ha
  have hUs : ∀ x : Bits (n+n), Uᴴ *ᵥ sVec x = Pi.single x (1 : ℂ) := by
    intro x; simp only [sVec, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hs_mem : ∀ x ∈ B, sVec x ∈ fixedSpace H := by
    intro x hxB; rw [hmem_iff]; intro y hyB
    rw [hUs, Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
  have hdecomp : ∀ w : QState (n+n), w ∈ fixedSpace H → w = ∑ x ∈ B, (Uᴴ *ᵥ w) x • sVec x := by
    intro w hw
    have hUw : Uᴴ *ᵥ w = ∑ x ∈ B, (Uᴴ *ᵥ w) x • Pi.single x (1 : ℂ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hyB : y ∈ B
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
        · intro h; exact (h hyB).elim
      · rw [(hmem_iff w).mp hw y hyB]
        symm; apply Finset.sum_eq_zero; intro x hxB
        simp [Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
    calc w = U *ᵥ (Uᴴ *ᵥ w) := by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      _ = U *ᵥ (∑ x ∈ B, (Uᴴ *ᵥ w) x • Pi.single x (1 : ℂ)) := congrArg (U *ᵥ ·) hUw
      _ = ∑ x ∈ B, (Uᴴ *ᵥ w) x • sVec x := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sVec]
  -- Compute `Module.finrank ℂ (fixedSpace H) = B.card` via explicit `Basis`
  let fB : B → fixedSpace H := fun x => ⟨sVec x.1, hs_mem x.1 x.2⟩
  have hfB_li : LinearIndependent ℂ fB := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x
    have hval : (∑ y : B, a y • sVec y.1) = 0 := by
      have := congrArg Subtype.val ha
      simpa [fB, AddSubmonoidClass.coe_finset_sum] using this
    have hU0 := congrArg (fun z : QState (n+n) => (Uᴴ *ᵥ z) x.1) hval
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hUs, Matrix.mulVec_zero, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hU0
    rw [Finset.sum_eq_single x] at hU0
    · simpa using hU0
    · intro y _ hyx; simp [Pi.single_eq_of_ne (fun h => hyx (Subtype.ext h.symm))]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hfB_span : ⊤ ≤ Submodule.span ℂ (Set.range fB) := by
    rintro ⟨w, hw⟩ _
    have hdw : (⟨w, hw⟩ : fixedSpace H) = ∑ x : B, (Uᴴ *ᵥ w) x.1 • fB x := by
      apply Subtype.ext
      simpa [fB, AddSubmonoidClass.coe_finset_sum, Finset.univ_eq_attach] using
        (hdecomp w hw).trans (Finset.sum_attach B (fun x => (Uᴴ *ᵥ w) x • sVec x)).symm
    rw [hdw]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let bC : Module.Basis B ℂ (fixedSpace H) := Module.Basis.mk hfB_li hfB_span
  have hfinrank : Module.finrank ℂ (fixedSpace H) = B.card := by
    rw [Module.finrank_eq_card_basis bC, Fintype.card_coe]
  have hnorm : normSq v = ∑ x ∈ B, ‖(Uᴴ *ᵥ v) x‖ ^ 2 := by
    rw [← normSq_unitary_mulVec hUc.1 v]
    unfold normSq
    symm
    apply Finset.sum_subset (Finset.subset_univ B)
    intro x _ hxB
    simp [(hmem_iff v).mp hv x hxB]
  rw [hfinrank, hnorm]
  have hbound : ∀ x ∈ B, lamM ((Uᴴ *ᵥ v) x • sVec x) ≤
      Real.sqrt ((2 : ℝ) ^ a) * ‖(Uᴴ *ᵥ v) x‖ := by
    intro x _
    have hsle : lamM (sVec x) ≤ Real.sqrt ((2 : ℝ) ^ a) := by
      rw [← Real.sqrt_sq (lamM_nonneg (sVec x))]
      exact Real.sqrt_le_sqrt (hs_cost x)
    calc lamM ((Uᴴ *ᵥ v) x • sVec x) ≤ ‖(Uᴴ *ᵥ v) x‖ * lamM (sVec x) := lamM_smul_le _ _
      _ ≤ Real.sqrt ((2 : ℝ) ^ a) * ‖(Uᴴ *ᵥ v) x‖ := by
        rw [mul_comm]; gcongr
  have hcost : lamM v ≤ Real.sqrt ((2 : ℝ) ^ a) * ∑ x ∈ B, ‖(Uᴴ *ᵥ v) x‖ := by
    conv_lhs => rw [hdecomp v hv]
    exact (lamM_finset_sum_le B _).trans ((Finset.sum_le_sum hbound).trans_eq (Finset.mul_sum _ _ _).symm)
  calc lamM v ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ a) * ∑ x ∈ B, ‖(Uᴴ *ᵥ v) x‖) ^ 2 :=
      pow_le_pow_left₀ (lamM_nonneg v) hcost 2
    _ = (2 : ℝ) ^ a * (∑ x ∈ B, ‖(Uᴴ *ᵥ v) x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ (2 : ℝ) ^ a * (B.card * ∑ x ∈ B, ‖(Uᴴ *ᵥ v) x‖ ^ 2) := by
      gcongr
      exact sq_sum_le_card_mul_sum_sq
    _ = _ := by ring

private lemma stabilizerState_mem_dim1_code {n : ℕ} (s : QState n) (hs : IsStabilizerState s) :
    ∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧ s ∈ C ∧ Module.finrank ℂ C = 1 := by
  classical
  obtain ⟨U, hU, rfl⟩ := hs
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
  -- All diagonal Paulis `Z^z`: `H₀ = {pauliW (0, z)}`
  let H : Set (Op n) := {M | ∃ z : Fin n → ZMod 2, M = U * pauliW (0, z) * Uᴴ}
  have hconj_mul : ∀ A B : Op n, (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    intro A B
    calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * (B * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = U * (A * B) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconj_cancel : ∀ A : Op n, Uᴴ * (U * A * Uᴴ) * U = A := by
    intro A
    calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hz_mul : ∀ z₁ z₂ : Fin n → ZMod 2, pauliW (0, z₁) * pauliW (0, z₂) = pauliW (0, z₁ + z₂) := by
    intro z₁ z₂
    ext y x
    simp only [Matrix.mul_apply, pauliW, Matrix.of_apply, Pi.zero_apply]
    have hdiag : ∀ (z : Fin n → ZMod 2) (a b : Bits n),
        (∏ i : Fin n, sigma1 0 (z i) (a i) (b i)) =
          if a = b then ∏ i : Fin n, (-1 : ℂ) ^ ((z i).val * (bit (b i)).val) else 0 := by
      intro z a b
      have hterm : ∀ i : Fin n, sigma1 0 (z i) (a i) (b i) =
          if a i = b i then (-1 : ℂ) ^ ((z i).val * (bit (b i)).val) else 0 := by
        intro i; unfold sigma1
        rcases zmod2_eq_0_or_1 (z i) with hz | hz <;> cases a i <;> cases b i <;>
          simp [bit, hz, zmod2_val_0, zmod2_val_1, zmod2_0_ne_1, zmod2_1_ne_0]
      simp_rw [hterm]
      exact prod_ite_eq_zero a b _
    simp_rw [hdiag]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · rw [hyx]; simp only [ite_true, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Pi.add_apply]
        rcases zmod2_eq_0_or_1 (z₁ i) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (z₂ i) with h2 | h2 <;>
          cases hxi : x i <;> simp [h1, h2, hxi, bit, zmod2_val_0, zmod2_val_1, zmod2_1_add_1]
      · rw [if_neg hyx, if_neg hyx, zero_mul]
    · intro b _ hbx; rw [if_neg hbx, mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hH_spg : IsSignedPauliGroup H := by
    refine ⟨⟨0, by change (1 : Op n) = U * pauliW (0 : PBar n) * Uᴴ; rw [pauliW_zero_eq_one, Matrix.mul_one, hU2]⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      refine ⟨z₁ + z₂, ?_⟩
      calc (U * pauliW (0, z₁) * Uᴴ) * (U * pauliW (0, z₂) * Uᴴ)
          = U * pauliW (0, z₁) * (Uᴴ * U) * pauliW (0, z₂) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (pauliW (0, z₁) * pauliW (0, z₂)) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * pauliW (0, z₁ + z₂) * Uᴴ := by rw [hz_mul]
    · rintro _ ⟨z, rfl⟩
      have hUc : IsCliffordUnitary Uᴴ := by
        rw [← Matrix.star_eq_conjTranspose]
        exact isCliffordUnitary_star hU
      simpa only [Matrix.conjTranspose_conjTranspose] using
        isSignedPauli_conj hUc (show IsSignedPauli (pauliW (0, z)) from ⟨_, Or.inl rfl⟩)
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      rw [hconj_mul, hconj_mul, hz_mul, hz_mul, add_comm]
    · rintro ⟨z, hz⟩
      have h1 : pauliW (0, z) = (-1 : Op n) := by
        rw [← hconj_cancel (pauliW (0, z)), ← hz]; simp [hU1]
      have h00 := congrArg (fun M : Op n => M (fun _ => false) (fun _ => false)) h1
      simp only [pauliW, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply_eq, Pi.zero_apply] at h00
      have hprod : (∏ i : Fin n, sigma1 0 (z i) false false) = 1 :=
        Finset.prod_eq_one fun i _ => by
          rcases zmod2_eq_0_or_1 (z i) with hi | hi <;> simp [sigma1, bit, hi, zmod2_val_0, zmod2_val_1]
      rw [hprod] at h00; norm_num at h00
  have hmem : U *ᵥ zeroState n ∈ fixedSpace H := by
    rw [mem_fixedSpace_iff]
    rintro _ ⟨z, rfl⟩
    have hz0 : pauliW (0, z) *ᵥ zeroState n = zeroState n := by
      ext y
      simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, zeroState, Pi.zero_apply]
      rw [Finset.sum_eq_single (fun _ => false)]
      · by_cases hy : y = fun _ => false
        · subst hy; simp only [ite_true, mul_one]
          exact Finset.prod_eq_one fun i _ => by
            rcases zmod2_eq_0_or_1 (z i) with hi | hi <;> simp [sigma1, bit, hi, zmod2_val_0, zmod2_val_1]
        · simp only [hy, ite_false, ite_true, mul_one]
          have hex : ∃ i, y i ≠ false := by by_contra h; push Not at h; exact hy (funext h)
          obtain ⟨i, hi⟩ := hex
          have hne_bit : bit true ≠ bit false + 0 := by simp [bit, zmod2_1_ne_0]
          have hytrue : y i = true := by cases h' : y i <;> simp_all
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by
            unfold sigma1; rw [hytrue, if_neg hne_bit])
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc (U * pauliW (0, z) * Uᴴ) *ᵥ (U *ᵥ zeroState n)
        = (U * pauliW (0, z) * (Uᴴ * U)) *ᵥ zeroState n := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (pauliW (0, z) *ᵥ zeroState n) := by rw [hU1, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = U *ᵥ zeroState n := by rw [hz0]
  have hzSingle (i : Fin n) : U * pauliW (zSingle i) * Uᴴ ∈ H := ⟨Pi.single i 1, rfl⟩
  have hfix_subset : fixedSpace H ≤ Submodule.span ℂ {U *ᵥ zeroState n} := by
    intro w hw
    let u := Uᴴ *ᵥ w
    have hu i : pauliW (zSingle i) *ᵥ u = u := by
      have h := congrArg (Uᴴ *ᵥ ·) ((mem_fixedSpace_iff H w).mp hw _ (hzSingle i))
      simpa only [u, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU1, Matrix.one_mul] using h
    have huv : u = u (fun _ => false) • zeroState n := by
      ext x
      by_cases hx : x = (fun _ => false)
      · subst x; simp [zeroState]
      · obtain ⟨i, hi⟩ : ∃ i, x i = true := by
          by_contra! h; exact hx (funext fun i => by cases hxi : x i <;> simp_all)
        have h := congrFun (hu i) x
        rw [pauliW_zSingle_mulVec, if_pos hi, neg_one_mul] at h
        have hx0 : u x = 0 := by linear_combination -(1 / 2 : ℂ) * h
        simp [hx0, zeroState, hx]
    have hw' : w = u (fun _ => false) • (U *ᵥ zeroState n) := by
      calc w = U *ᵥ u := by rw [show u = Uᴴ *ᵥ w from rfl, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
        _ = _ := by
          conv_lhs => rw [huv]
          rw [Matrix.mulVec_smul]
    rw [hw']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hspan : fixedSpace H = Submodule.span ℂ {U *ᵥ zeroState n} :=
    le_antisymm hfix_subset (Submodule.span_le.mpr (by simpa using hmem))
  refine ⟨fixedSpace H, ⟨H, hH_spg, rfl⟩, hmem, ?_⟩
  have hnonzero : U *ᵥ zeroState n ≠ 0 := by
    intro h
    have := normSq_stabilizer (show IsStabilizerState (U *ᵥ zeroState n) from ⟨U, hU, rfl⟩)
    simp [h, normSq] at this
  rw [hspan, finrank_span_singleton hnonzero]

set_option maxHeartbeats 800000 in
private theorem weighted_clustering {n : ℕ} (K r : ℕ) (hK : 2 ≤ K) (hr : 2 ≤ r) (hrK : r ≤ K) (a t : ℕ)
    (ht : t ≤ K) (c : Fin t → ℂ) (s : Fin t → QState (n + n)) (hs : ∀ i, IsStabilizerState (s i))
    (hcost : ∀ i, lamM (s i) ^ 2 ≤ (2 : ℝ) ^ a)
    (v : QState (n + n)) (hv : v = ∑ i, c i • s i) :
    (∃ C : Submodule ℂ (QState (n + n)), IsStabilizerCode C ∧
        (Module.finrank ℂ C : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C) ∨
      lamM v ^ 2 ≤ (2 : ℝ) ^ a * (2 * (K : ℝ)) ^ (4 * r) * normSq v := by
  classical
  have h2K_ge : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by linarith
  -- Partition of `Fin t` into disjoint nonempty clusters with stabilizer codes of bounded dimension
  let ValidPart (m : ℕ) (I : Fin m → Finset (Fin t)) (C : Fin m → Submodule ℂ (QState (n + n))) : Prop :=
    (∀ a, (I a).Nonempty) ∧
    (∀ a b, a ≠ b → Disjoint (I a) (I b)) ∧
    (∀ i : Fin t, ∃ a : Fin m, i ∈ I a) ∧
    (∀ a, IsStabilizerCode (C a)) ∧
    (∀ a, ∀ i ∈ I a, s i ∈ C a) ∧
    (∀ a, (Module.finrank ℂ (C a) : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * ((I a).card - 1)))
  -- Strong induction on the number of clusters `m`!
  have hind : ∀ (m : ℕ), ∀ (I : Fin m → Finset (Fin t)) (C : Fin m → Submodule ℂ (QState (n + n))),
      ValidPart m I C →
      (∀ a, (I a).card < r) →
      (∃ C₀ : Submodule ℂ (QState (n + n)), IsStabilizerCode C₀ ∧
          (Module.finrank ℂ C₀ : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C₀) ∨
        lamM v ^ 2 ≤ (2 : ℝ) ^ a * (2 * (K : ℝ)) ^ (4 * r) * normSq v := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro I C hV hlt
      rcases hV with ⟨hNe, hDisj, hCov, hCode, hIn, hDim⟩
      -- Bound `m ≤ t ≤ K` from disjoint nonempty clusters in `Fin t`!
      have hm_le_t : m ≤ t := by
        let pick : Fin m → Fin t := fun a => (hNe a).choose
        have hpick_inj : Function.Injective pick := by
          intro a b hab
          by_contra hne
          have hmem_b : pick a ∈ I b := hab ▸ (hNe b).choose_spec
          exact Finset.disjoint_left.mp (hDisj a b hne) (hNe a).choose_spec hmem_b
        have hle := Fintype.card_le_of_injective pick hpick_inj
        simpa using hle
      have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hm_le_t ht
      -- Choose orthogonal projector `P a` for each cluster `a`
      have hP_ex : ∀ a : Fin m, ∃ P : Op (n + n), IsOrthProj P (C a) := by
        intro a
        obtain ⟨H, hH, hCe⟩ := hCode a
        exact ⟨codeProj H hH, hCe ▸ codeProj_isOrthProj H hH⟩
      let P : Fin m → Op (n + n) := fun a => Classical.choose (hP_ex a)
      have hP : ∀ a, IsOrthProj (P a) (C a) := fun a => Classical.choose_spec (hP_ex a)
      -- Dichotomy: does there exist `a ≠ b` with `opNorm (P a * P b) ≥ 1 / (2 * K)`?
      by_cases hmerge : ∃ a b : Fin m, a ≠ b ∧ (1 : ℝ) / (2 * (K : ℝ)) ≤ opNorm (P a * P b)
      · obtain ⟨a, b, hab, hη_ge⟩ := hmerge
        have hη_pos : 0 < opNorm (P a * P b) := lt_of_lt_of_le (by positivity) hη_ge
        obtain ⟨Cab, hCab_code, hCa_le, hCb_le, hCab_dim⟩ :=
          lemma_3_2 (C a) (C b) (hCode a) (hCode b) (P a) (P b) (hP a) (hP b)
            (opNorm (P a * P b)) rfl hη_pos
        have hIab_card : (I a ∪ I b).card = (I a).card + (I b).card :=
          Finset.card_union_of_disjoint (hDisj a b hab)
        have hCab_dim' : (Module.finrank ℂ Cab : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := by
          have ha1 : 1 ≤ (I a).card := Finset.card_pos.mpr (hNe a)
          have hb1 : 1 ≤ (I b).card := Finset.card_pos.mpr (hNe b)
          have hη_sq_inv : 1 / opNorm (P a * P b) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 := by
            have h1 : (1 / (2 * (K : ℝ))) ^ 2 ≤ opNorm (P a * P b) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hη_ge 2
            rw [div_le_iff₀ (sq_pos_of_pos hη_pos)]
            calc (1 : ℝ) = (2 * (K : ℝ)) ^ 2 * (1 / (2 * (K : ℝ))) ^ 2 := by field_simp [ne_of_gt h2K_pos]
              _ ≤ (2 * (K : ℝ)) ^ 2 * opNorm (P a * P b) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          have hexp : 2 * ((I a).card - 1) + 2 * ((I b).card - 1) + 2 =
              2 * ((I a ∪ I b).card - 1) := by omega
          calc (Module.finrank ℂ Cab : ℝ)
              ≤ (Module.finrank ℂ (C a) : ℝ) * (Module.finrank ℂ (C b) : ℝ) / opNorm (P a * P b) ^ 2 := hCab_dim
            _ = (Module.finrank ℂ (C a) : ℝ) * (Module.finrank ℂ (C b) : ℝ) * (1 / opNorm (P a * P b) ^ 2) := by ring
            _ ≤ (2 * (K : ℝ)) ^ (2 * ((I a).card - 1)) * (2 * (K : ℝ)) ^ (2 * ((I b).card - 1)) * (2 * (K : ℝ)) ^ 2 := by
                gcongr
                · exact hDim a
                · exact hDim b
            _ = (2 * (K : ℝ)) ^ (2 * ((I a).card - 1) + 2 * ((I b).card - 1) + 2) := by
                rw [pow_add, pow_add]
            _ = (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := by rw [hexp]
        -- Check whether the merged cluster `I a ∪ I b` has reached size `≥ r`!
        by_cases hbig : r ≤ (I a ∪ I b).card
        · left
          refine ⟨Cab, hCab_code, ?_, ?_⟩
          · have hbound_exp : 2 * ((I a ∪ I b).card - 1) ≤ 4 * r := by
              have := hlt a; have := hlt b; omega
            calc (Module.finrank ℂ Cab : ℝ)
                ≤ (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := hCab_dim'
              _ ≤ (2 * (K : ℝ)) ^ (4 * r) := pow_le_pow_right₀ h2K_ge hbound_exp
          · unfold countIn
            have hsub : I a ∪ I b ⊆ Finset.univ.filter (fun i => s i ∈ Cab) := by
              intro i hi
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ i, ?_⟩
              rcases Finset.mem_union.mp hi with hia | hib
              · exact hCa_le (hIn a i hia)
              · exact hCb_le (hIn b i hib)
            exact le_trans hbig (Finset.card_le_card hsub)
        · -- Otherwise `|I a ∪ I b| < r`, form a strictly smaller partition of size `m - 1` and invoke `ih`!
          have hm_pos : 1 ≤ m := by
            have := a.2; omega
          -- Reindex `Fin m \ {b}` via `Fin (m - 1)`!
          let e : Fin (m - 1) ≃ {x : Fin m // x ≠ b} :=
            (Fintype.equivFinOfCardEq (by
              have h1 : Fintype.card {x : Fin m // x = b} = 1 := Fintype.card_unique
              rw [Fintype.card_subtype_compl, Fintype.card_fin, h1])).symm
          let I' : Fin (m - 1) → Finset (Fin t) := fun j =>
            if (e j).1 = a then I a ∪ I b else I (e j).1
          let C' : Fin (m - 1) → Submodule ℂ (QState (n + n)) := fun j =>
            if (e j).1 = a then Cab else C (e j).1
          refine ih (m - 1) (by omega) I' C' ?_ ?_
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; dsimp only [I']; split_ifs
              · exact (hNe a).mono Finset.subset_union_left
              · exact hNe _
            · intro j₁ j₂ hjne
              have hene : (e j₁).1 ≠ (e j₂).1 := fun h => hjne (e.injective (Subtype.ext h))
              dsimp only [I']
              split_ifs with h1 h2 h2
              · exact absurd (h1.trans h2.symm) hene
              · rw [Finset.disjoint_union_left]
                exact ⟨hDisj a _ (Ne.symm h2), hDisj b _ (Ne.symm (e j₂).2)⟩
              · rw [Finset.disjoint_union_right]
                exact ⟨hDisj _ a h1, hDisj _ b (e j₁).2⟩
              · exact hDisj _ _ hene
            · intro i
              obtain ⟨x, hx⟩ := hCov i
              by_cases hxb : x = b
              · subst hxb
                refine ⟨e.symm ⟨a, hab⟩, ?_⟩
                simp only [I', Equiv.apply_symm_apply, ite_true]
                exact Finset.mem_union_right _ hx
              · refine ⟨e.symm ⟨x, hxb⟩, ?_⟩
                simp only [I', Equiv.apply_symm_apply]
                split_ifs with hxa
                · subst hxa; exact Finset.mem_union_left _ hx
                · exact hx
            · intro j; by_cases hja : (e j).1 = a
              · simp only [C', hja, ite_true]; exact hCab_code
              · simp only [C', hja, ite_false]; exact hCode _
            · intro j i hi; by_cases hja : (e j).1 = a
              · simp only [I', C', hja, ite_true] at hi ⊢
                rcases Finset.mem_union.mp hi with hia | hib
                · exact hCa_le (hIn a i hia)
                · exact hCb_le (hIn b i hib)
              · simp only [I', C', hja, ite_false] at hi ⊢
                exact hIn _ i hi
            · intro j; by_cases hja : (e j).1 = a
              · have hIj : I' j = I a ∪ I b := if_pos hja
                have hCj : C' j = Cab := if_pos hja
                rw [hIj, hCj]; exact hCab_dim'
              · have hIj : I' j = I (e j).1 := if_neg hja
                have hCj : C' j = C (e j).1 := if_neg hja
                rw [hIj, hCj]; exact hDim _
          · intro j; dsimp only [I']; split_ifs
            · omega
            · exact hlt _
      · -- Subcase B: No pair `a ≠ b` has `opNorm (P a * P b) ≥ 1 / (2 * K)`!
        push Not at hmerge
        right
        let va : Fin m → QState (n + n) := fun a => ∑ i ∈ I a, c i • s i
        have hva_mem : ∀ a, va a ∈ C a := fun a =>
          Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hIn a i hi)
        have hv_eq : v = ∑ a : Fin m, va a := by
          rw [hv]
          have hbiUnion : (Finset.univ : Finset (Fin m)).biUnion I = Finset.univ := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            exact hCov i
          rw [← hbiUnion, Finset.sum_biUnion (fun a _ b _ hab => hDisj a b hab)]
        -- Step B1: Cross-term bound `|inner (va a) (va b)| ≤ (1 / (2K)) * vnorm (va a) * vnorm (va b)` for `a ≠ b`
        have hcross : ∀ a b : Fin m, a ≠ b →
            ‖inner (va a) (va b)‖ ≤ (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
          intro a b hab
          have hPa : P a *ᵥ va a = va a := ((hP a).2.2 (va a)).mp (hva_mem a)
          have hPb : P b *ᵥ va b = va b := ((hP b).2.2 (va b)).mp (hva_mem b)
          have hin_eq : inner (va a) (va b) = inner (va a) ((P a * P b) *ᵥ va b) := by
            conv_lhs => rw [← hPa, ← hPb]
            rw [inner_mulVec_left, (hP a).2.1, Matrix.mulVec_mulVec]
          rw [hin_eq]
          calc ‖inner (va a) ((P a * P b) *ᵥ va b)‖
              ≤ vnorm (va a) * vnorm ((P a * P b) *ᵥ va b) := inner_cauchy_schwarz _ _
            _ ≤ vnorm (va a) * (opNorm (P a * P b) * vnorm (va b)) :=
                mul_le_mul_of_nonneg_left (vnorm_mulVec_le_opNorm _ _) (Real.sqrt_nonneg _)
            _ ≤ vnorm (va a) * ((1 / (2 * (K : ℝ))) * vnorm (va b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (le_of_lt (hmerge a b hab)) (Real.sqrt_nonneg _))
                  (Real.sqrt_nonneg _)
            _ = (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by ring
        -- Step B2: `normSq v ≥ (1 / 2) * ∑ a, normSq (va a)`
        have hnorm_lb : (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) ≤ normSq v := by
          have hexp : normSq v = ∑ a : Fin m, normSq (va a) +
              ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re := by
            rw [hv_eq, normSq_eq_inner_re, inner_finset_sum_left, Complex.re_sum]
            have hrow : ∀ a : Fin m, (inner (va a) (∑ b : Fin m, va b)).re =
                normSq (va a) + ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re := by
              intro a
              rw [inner_finset_sum_right, Complex.re_sum,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ a), normSq_eq_inner_re]
            simp_rw [hrow]
            rw [Finset.sum_add_distrib]
          have hoff_bound : -(∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re) ≤
              (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) := by
            have h1 : -(∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re) ≤
                ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun b hb => ?_
              have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              calc -((inner (va a) (va b)).re) ≤ |(inner (va a) (va b)).re| := neg_le_abs _
                _ ≤ ‖inner (va a) (va b)‖ := Complex.abs_re_le_norm _
                _ ≤ (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := hcross a b hab
            have h2 : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) ≤
                (1 / (2 * (K : ℝ))) * (∑ a : Fin m, vnorm (va a)) ^ 2 := by
              have hsub : ∀ a : Fin m,
                  ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) ≤
                  ∑ b : Fin m, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
                intro a
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a Finset.univ)
                  (fun b _ _ => mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              calc ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b)
                  ≤ ∑ a : Fin m, ∑ b : Fin m, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) :=
                    Finset.sum_le_sum fun a _ => hsub a
                _ = (1 / (2 * (K : ℝ))) * (∑ a : Fin m, vnorm (va a)) ^ 2 := by
                    rw [sq, Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _ => by ring
            have h3 : (∑ a : Fin m, vnorm (va a)) ^ 2 ≤ (m : ℝ) * ∑ a : Fin m, normSq (va a) := by
              have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun a => vnorm (va a))
              simp only [Finset.card_univ, Fintype.card_fin] at hcs
              have hsq : ∑ a : Fin m, vnorm (va a) ^ 2 = ∑ a : Fin m, normSq (va a) :=
                Finset.sum_congr rfl fun a _ => Real.sq_sqrt (normSq_nonneg (va a))
              rwa [hsq] at hcs
            have h4 : (1 / (2 * (K : ℝ))) * ((m : ℝ) * ∑ a : Fin m, normSq (va a)) ≤
                (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) := by
              have hdiv : (1 / (2 * (K : ℝ))) * (m : ℝ) ≤ 1 / 2 := by
                rw [show (1 / (2 * (K : ℝ))) * (m : ℝ) = (m : ℝ) / (2 * (K : ℝ)) by ring,
                  div_le_iff₀ h2K_pos]
                linarith
              calc (1 / (2 * (K : ℝ))) * ((m : ℝ) * ∑ a : Fin m, normSq (va a))
                  = ((1 / (2 * (K : ℝ))) * (m : ℝ)) * ∑ a : Fin m, normSq (va a) := by ring
                _ ≤ (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) :=
                    mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
            exact le_trans h1 (le_trans h2 (le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) h4))
          linarith
        let F : ℝ := (2 : ℝ) ^ a * (2 * (K : ℝ)) ^ (2 * r)
        have hF : 0 ≤ F := by positivity
        have hlocal (j : Fin m) : lamM (va j) ≤ Real.sqrt F * vnorm (va j) := by
          obtain ⟨i, hi⟩ := hNe j
          have hc := lamM_code_bound (C j) (hCode j) (s i) (hs i) (hIn j i hi) a
            (hcost i) (va j) (hva_mem j)
          have hdim : (Module.finrank ℂ (C j) : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * r) :=
            (hDim j).trans (pow_le_pow_right₀ h2K_ge (by have := hlt j; omega))
          have hsq : lamM (va j) ^ 2 ≤ (Real.sqrt F * vnorm (va j)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hF, vnorm, Real.sq_sqrt (normSq_nonneg _)]
            exact hc.trans (by unfold F; gcongr; exact normSq_nonneg _)
          exact (sq_le_sq₀ (lamM_nonneg _) (by unfold vnorm; positivity)).mp hsq
        have hsum : lamM v ≤ Real.sqrt F * ∑ j : Fin m, vnorm (va j) := by
          conv_lhs => rw [hv_eq]
          exact (lamM_finset_sum_le Finset.univ va).trans
            ((Finset.sum_le_sum (fun j _ => hlocal j)).trans_eq (Finset.mul_sum _ _ _).symm)
        have hcs : (∑ j : Fin m, vnorm (va j)) ^ 2 ≤ (m : ℝ) * ∑ j, normSq (va j) := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun a => vnorm (va a))
          simp only [Finset.card_univ, Fintype.card_fin, vnorm, Real.sq_sqrt (normSq_nonneg _)] at h1
          simpa only [vnorm] using h1
        have hfactor : F * (2 * (m : ℝ)) ≤ (2 : ℝ) ^ a * (2 * (K : ℝ)) ^ (4 * r) := by
          unfold F
          rw [mul_assoc]
          gcongr
          calc (2 * (K : ℝ)) ^ (2 * r) * (2 * (m : ℝ))
              ≤ (2 * (K : ℝ)) ^ (2 * r) * (2 * (K : ℝ)) := by gcongr
            _ = (2 * (K : ℝ)) ^ (2 * r + 1) := by rw [pow_succ]
            _ ≤ (2 * (K : ℝ)) ^ (4 * r) := pow_le_pow_right₀ h2K_ge (by omega)
        calc lamM v ^ 2 ≤ (Real.sqrt F * ∑ j : Fin m, vnorm (va j)) ^ 2 :=
            pow_le_pow_left₀ (lamM_nonneg v) hsum 2
          _ ≤ F * ((m : ℝ) * ∑ j, normSq (va j)) := by
            rw [mul_pow, Real.sq_sqrt hF]; gcongr
          _ = (F * (2 * (m : ℝ))) * ((1 / 2 : ℝ) * ∑ j, normSq (va j)) := by ring
          _ ≤ _ := mul_le_mul hfactor hnorm_lb
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)) (by positivity)
  -- Initialize singleton partition `I₀ i = {i}`, `C₀ i = dim-1 stabilizer code containing s i`!
  have hC₀_ex : ∀ i : Fin t, ∃ C : Submodule ℂ (QState (n + n)), IsStabilizerCode C ∧ s i ∈ C ∧ Module.finrank ℂ C = 1 :=
    fun i => stabilizerState_mem_dim1_code (s i) (hs i)
  let I₀ : Fin t → Finset (Fin t) := fun i => {i}
  let C₀ : Fin t → Submodule ℂ (QState (n + n)) := fun i => Classical.choose (hC₀_ex i)
  have hC₀ : ∀ i, IsStabilizerCode (C₀ i) ∧ s i ∈ C₀ i ∧ Module.finrank ℂ (C₀ i) = 1 :=
    fun i => Classical.choose_spec (hC₀_ex i)
  refine hind t I₀ C₀ ?_ ?_
  · refine ⟨fun i => Finset.singleton_nonempty i, ?_, fun i => ⟨i, Finset.mem_singleton_self i⟩,
      fun i => (hC₀ i).1, ?_, ?_⟩
    · intro a b hab; simp [I₀, hab]
    · intro a i hi; rw [Finset.mem_singleton.mp hi]; exact (hC₀ a).2.1
    · intro a; simp [I₀, (hC₀ a).2.2]
  · intro i; simp [I₀]; omega

private theorem normSq_zero {m : ℕ} : normSq (0 : QState m) = 0 := by simp [normSq]

private theorem lamM_le_of_sq_le {n : ℕ} {w : QState (n + n)} {x : ℝ} (h : lamM w ^ 2 ≤ x) :
    lamM w ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq (lamM_nonneg w)]
  exact Real.sqrt_le_sqrt h

set_option maxHeartbeats 800000 in
private theorem weighted_elimination {n : ℕ} (D b : ℝ) (hb : 0 ≤ b) (a r t : ℕ)
    (hr : 0 < r) (c : Fin t → ℂ) (s : Fin t → QState (n + n))
    (hs : ∀ i, IsStabilizerState (s i)) (hcost : ∀ i, lamM (s i) ^ 2 ≤ (2 : ℝ) ^ a)
    (v : QState (n + n)) (hv : v = ∑ i, c i • s i)
    (C : Submodule ℂ (QState (n + n))) (hC : IsStabilizerCode C)
    (hdim : (Module.finrank ℂ C : ℝ) ≤ D) (hcount : r ≤ countIn s C)
    (hrec : ∀ m : ℕ, m ≤ t - r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState (n + n)),
      (∀ i, IsStabilizerState (s' i)) → (∀ i, lamM (s' i) ^ 2 ≤ (2 : ℝ) ^ (a+1)) →
      lamM (∑ i, c' i • s' i) ^ 2 ≤ (2 : ℝ) ^ (a+1) * b * normSq (∑ i, c' i • s' i)) :
    lamM v ^ 2 ≤ (2 : ℝ) ^ a * (D + 4 * b) * normSq v := by
  classical
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hdim
  obtain ⟨H, hH, rfl⟩ := hC
  let G := (isSignedPauliGroup_finite hH).toFinset
  let N : ℝ := G.card
  have hGN : 0 < G.card := Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hH.1⟩
  have hN : 0 < N := by change (0 : ℝ) < (G.card : ℝ); exact_mod_cast hGN
  have hNc : (G.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hGN.ne'
  have hG g (hg : g ∈ G) : g ∈ H := (Set.Finite.mem_toFinset _).mp hg
  let P := codeProj H hH
  have hP := codeProj_isOrthProj H hH
  let vC := P *ᵥ v
  let vP := v - vC
  have hvC_mem : vC ∈ fixedSpace H := by
    apply (hP.2.2 _).mpr
    dsimp [vC, P]
    rw [Matrix.mulVec_mulVec, hP.1]
  have hvsplit : v = vC + vP := by dsimp [vP]; abel
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin t, s i ∈ fixedSpace H := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hr.trans_le hcount)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hCv : lamM vC ^ 2 ≤ (2 : ℝ) ^ a * D * normSq vC :=
    (lamM_code_bound _ ⟨H, hH, rfl⟩ _ (hs i₀) hi₀ a (hcost i₀) _ hvC_mem).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (by positivity)) (normSq_nonneg _))
  have hP' : (1 - P) * (1 - P) = 1 - P ∧ (1 - P)ᴴ = 1 - P := by
    change P * P = P ∧ Pᴴ = P ∧ _ at hP
    refine ⟨?_, by simp [hP.2.1]⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP.1, sub_self, sub_zero]
  have hcy : normSq vC = (inner v (P *ᵥ v)).re := normSq_proj_eq_inner hP.1 hP.2.1 v
  have hprojP : vP = (1 - P) *ᵥ v := by simp [vC, vP, Matrix.sub_mulVec]
  have hpyth : normSq v = normSq vC + normSq vP := by
    rw [hcy, hprojP, normSq_proj_eq_inner hP'.1 hP'.2, Matrix.sub_mulVec, Matrix.one_mulVec,
      inner_sub_right, Complex.sub_re, ← normSq_eq_inner_re]
    ring
  let z := fun g : Op (n+n) => pauliProj g *ᵥ v
  have havg : vP = ((2 : ℂ) / (G.card : ℂ)) • ∑ g ∈ G, z g := by
    have hmat : 1 - P = ((2 : ℂ) / (G.card : ℂ)) • ∑ g ∈ G, pauliProj g := by
      change 1 - (G.card : ℂ)⁻¹ • (∑ g ∈ G, g) = _
      simp only [pauliProj, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, smul_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, show (2 : ℂ) / (G.card : ℂ) * (1 / 2) = (G.card : ℂ)⁻¹ by field_simp,
        smul_sub, smul_smul, inv_mul_cancel₀ hNc, one_smul]
    rw [hprojP, hmat, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hnorm : (∑ g ∈ G, normSq (z g)) = (N / 2) * normSq vP := by
    have hz (g : Op (n+n)) (hg : g ∈ G) : normSq (z g) = (inner v (z g)).re :=
      normSq_proj_eq_inner (pauliProj_proj (hH.2.2.1 g (hG g hg))).1
        (pauliProj_proj (hH.2.2.1 g (hG g hg))).2 v
    rw [Finset.sum_congr rfl hz, ← Complex.re_sum, ← inner_finset_sum_right]
    have hsum : (∑ g ∈ G, z g) = ((G.card : ℂ) / 2) • vP := by
      conv_rhs => rw [havg]
      rw [smul_smul, show (G.card : ℂ) / 2 * ((2 : ℂ) / (G.card : ℂ)) = 1 by field_simp, one_smul]
    rw [hsum, inner_smul_right, show (G.card : ℂ) / 2 = ((N / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    congr 1
    rw [hprojP, normSq_proj_eq_inner hP'.1 hP'.2]
  have hzbound (g : Op (n+n)) (hg : g ∈ G) :
      lamM (z g) ^ 2 ≤ (2 : ℝ) ^ (a+1) * b * normSq (z g) := by
    let J := Finset.univ.filter fun i : Fin t => z g ≠ 0 ∧ pauliProj g *ᵥ s i ≠ 0
    have hJcard : J.card ≤ t - r := by
      let Iout := Finset.univ.filter fun i : Fin t => s i ∉ fixedSpace H
      have hsub : J ⊆ Iout := by
        intro i hi
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        have hfix := (mem_fixedSpace_iff H _).mp hmem g (hG g hg)
        have hp := (Finset.mem_filter.mp hi).2.2
        simp [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, hfix] at hp
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
        (p := fun i => s i ∈ fixedSpace H)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      change countIn s (fixedSpace H) + Iout.card = t at hcard
      exact (Finset.card_le_card hsub).trans (by omega)
    by_cases hz0 : z g = 0
    · simp [hz0, lamM_zero, normSq_zero]
    have hpost (j : J) : ∃ (coef : ℂ) (u : QState (n+n)), IsStabilizerState u ∧
        pauliProj g *ᵥ s j.1 = coef • u ∧ lamM u ^ 2 ≤ (2 : ℝ) ^ (a+1) :=
      (lamM_stabilizer_postselection (hH.2.2.1 g (hG g hg)) (hs j.1) (hcost j.1)).resolve_left
        (Finset.mem_filter.mp j.2).2.2
    choose coef u hu heq hucost using hpost
    let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let c' (j : Fin J.card) : ℂ := c (e j).1 * coef (e j)
    let s' (j : Fin J.card) := u (e j)
    have hz : z g = ∑ j : Fin J.card, c' j • s' j := by
      dsimp only [z]
      rw [hv, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul]
      have hsub : (∑ i ∈ J, c i • (pauliProj g *ᵥ s i)) = ∑ i : Fin t, c i • (pauliProj g *ᵥ s i) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have he : pauliProj g *ᵥ s i = 0 := by simpa [J, hz0] using hi
        simp [he]
      rw [← hsub, ← Finset.sum_attach J (fun i => c i • (pauliProj g *ᵥ s i)), Finset.attach_eq_univ]
      simp_rw [heq, smul_smul]
      exact (Fintype.sum_equiv e _ _ (fun j => rfl)).symm
    rw [hz]
    exact hrec J.card hJcard c' s' (fun j => hu _) (fun j => hucost _)
  have hvPbound : lamM vP ^ 2 ≤ (2 : ℝ) ^ a * (4 * b) * normSq vP := by
    have hcostP : lamM vP ≤ (2 / N) * ∑ g ∈ G, lamM (z g) := by
      rw [havg]
      have hscale := lamM_smul_le ((2 : ℂ) / (G.card : ℂ)) (∑ g ∈ G, z g)
      rw [norm_div, Complex.norm_two, Complex.norm_natCast] at hscale
      exact hscale.trans (mul_le_mul_of_nonneg_left (lamM_finset_sum_le G z) (div_nonneg (by norm_num) hN.le))
    calc
      lamM vP ^ 2 ≤ ((2 / N) * ∑ g ∈ G, lamM (z g)) ^ 2 := pow_le_pow_left₀ (lamM_nonneg _) hcostP 2
      _ ≤ (2 / N) ^ 2 * (N * ∑ g ∈ G, lamM (z g) ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
      _ ≤ (2 / N) ^ 2 * (N * ∑ g ∈ G, (2 : ℝ) ^ (a+1) * b * normSq (z g)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hzbound) hN.le) (sq_nonneg _)
      _ = (2 : ℝ) ^ a * (4 * b) * normSq vP := by
        rw [← Finset.mul_sum, hnorm, pow_succ]
        field_simp [hN.ne'] <;> ring
  let F := (2 : ℝ) ^ a * D
  let F' := (2 : ℝ) ^ a * (4 * b)
  have hF : 0 ≤ F := by positivity
  have hF' : 0 ≤ F' := by positivity
  have hsum : lamM v ≤ Real.sqrt F * Real.sqrt (normSq vC) + Real.sqrt F' * Real.sqrt (normSq vP) := by
    conv_lhs => rw [hvsplit]
    refine (lamM_add_le vC vP).trans (add_le_add ?_ ?_)
    · rw [← Real.sqrt_mul hF]; exact lamM_le_of_sq_le hCv
    · rw [← Real.sqrt_mul hF']; exact lamM_le_of_sq_le hvPbound
  calc
    lamM v ^ 2 ≤ (Real.sqrt F * Real.sqrt (normSq vC) + Real.sqrt F' * Real.sqrt (normSq vP)) ^ 2 :=
      pow_le_pow_left₀ (lamM_nonneg _) hsum 2
    _ ≤ (Real.sqrt F ^ 2 + Real.sqrt F' ^ 2) *
        (Real.sqrt (normSq vC) ^ 2 + Real.sqrt (normSq vP) ^ 2) := by
      nlinarith only [sq_nonneg (Real.sqrt F * Real.sqrt (normSq vP) - Real.sqrt F' * Real.sqrt (normSq vC))]
    _ = _ := by rw [Real.sq_sqrt hF, Real.sq_sqrt hF', Real.sq_sqrt (normSq_nonneg _),
        Real.sq_sqrt (normSq_nonneg _), ← hpyth]; unfold F F'; ring

private noncomputable def geometricFactor (m : ℕ) : ℝ := ((4 : ℝ) ^ m - 1) / 3

private theorem geometricFactor_nonneg (m : ℕ) : 0 ≤ geometricFactor m := by
  unfold geometricFactor
  exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)

private theorem geometricFactor_mono : Monotone geometricFactor := by
  intro m p h
  unfold geometricFactor
  gcongr <;> norm_num

private theorem geometricFactor_succ (m : ℕ) : geometricFactor (m+1) = 1 + 4 * geometricFactor m := by
  unfold geometricFactor
  rw [pow_succ]
  ring

private theorem countIn_le {m t : ℕ} (s : Fin t → QState m) (C : Submodule ℂ (QState m)) :
    countIn s C ≤ t := by
  classical
  unfold countIn
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => s i ∈ C)

private theorem weighted_single_bound {n : ℕ} (t a : ℕ) (c : Fin t → ℂ) (s : Fin t → QState (n+n))
    (hs : ∀ i, IsStabilizerState (s i)) (hcost : ∀ i, lamM (s i)^2 ≤ (2 : ℝ)^a) :
    lamM (∑ i, c i • s i)^2 ≤ (2 : ℝ)^a * geometricFactor t * normSq (∑ i, c i • s i) := by
  classical
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    cases t with
    | zero => simp [lamM_zero, normSq_zero]
    | succ t =>
      obtain ⟨C, hC, hsC, hdim⟩ := stabilizerState_mem_dim1_code (s 0) (hs 0)
      have hcount : 1 ≤ countIn s C := Finset.card_pos.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC⟩⟩
      rw [geometricFactor_succ]
      refine weighted_elimination 1 (geometricFactor t) (geometricFactor_nonneg t) a 1 (t+1)
        (by decide) c s hs hcost _ rfl C hC (by simp [hdim]) hcount ?_
      intro m hm c' s' hs' hcost'
      have him := ih m (by omega) (a+1) c' s' hs' hcost'
      have hmono : geometricFactor m ≤ geometricFactor t := geometricFactor_mono (by omega)
      exact him.trans (by gcongr; exact normSq_nonneg _)

private theorem weighted_block_bound {n : ℕ} (K r : ℕ) (hK : 2 ≤ K) (hr : 2 ≤ r) (hrK : r ≤ K)
    (t : ℕ) (ht : t ≤ K) (a : ℕ) (c : Fin t → ℂ) (s : Fin t → QState (n+n))
    (hs : ∀ i, IsStabilizerState (s i)) (hcost : ∀ i, lamM (s i)^2 ≤ (2 : ℝ)^a) :
    lamM (∑ i, c i • s i)^2 ≤ (2 : ℝ)^a * ((2 * (K : ℝ)) ^ (4*r) * geometricFactor (t/r+1)) *
      normSq (∑ i, c i • s i) := by
  classical
  let D := (2 * (K : ℝ)) ^ (4*r)
  have hD : 0 ≤ D := by positivity
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    rcases weighted_clustering K r hK hr hrK a t ht c s hs hcost _ rfl with ⟨C, hC, hdim, hcount⟩ | hno
    · have hrt := hcount.trans (countIn_le s C)
      have hrpos : 0 < r := by omega
      have hdiv : (t-r)/r + 1 = t/r := by
        conv_rhs => rw [show t = (t-r) + r by omega]
        exact (Nat.add_div_right _ hrpos).symm
      let b := D * geometricFactor (t/r)
      have hb : 0 ≤ b := mul_nonneg hD (geometricFactor_nonneg _)
      have hrec : ∀ m : ℕ, m ≤ t-r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState (n+n)),
          (∀ i, IsStabilizerState (s' i)) → (∀ i, lamM (s' i)^2 ≤ (2 : ℝ)^(a+1)) →
          lamM (∑ i, c' i • s' i)^2 ≤ (2 : ℝ)^(a+1) * b * normSq (∑ i, c' i • s' i) := by
        intro m hm c' s' hs' hcost'
        have hh := ih m (by omega) (by omega) (a+1) c' s' hs' hcost'
        have hdiv_le : m/r+1 ≤ t/r := hdiv ▸ Nat.succ_le_succ (Nat.div_le_div_right hm)
        have hF := geometricFactor_mono hdiv_le
        exact hh.trans (by unfold b D; gcongr; exact normSq_nonneg _)
      have hc := weighted_elimination D b hb a r t hrpos c s hs hcost _ rfl C hC hdim hcount hrec
      have heq : D + 4*b = D * geometricFactor (t/r+1) := by unfold b; rw [geometricFactor_succ]; ring
      rwa [heq] at hc
    · have hF : 1 ≤ geometricFactor (t/r+1) := by
        calc (1 : ℝ) = geometricFactor 1 := by norm_num [geometricFactor]
          _ ≤ _ := geometricFactor_mono (Nat.succ_pos (t/r))
      exact hno.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hD hF) (by positivity)) (normSq_nonneg _))

private theorem clifford_finite_bound (n k : ℕ) (A : Op n) (hA : cliffRank A ≤ k) :
    (2 ≤ k → ∀ r : ℕ, 2 ≤ r → r ≤ k →
      lamC A ^ 2 ≤ (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) *
        ((2 : ℝ) ^ n)⁻¹ * frobSq A) ∧
    (1 ≤ k → lamC A ^ 2 ≤ (((4 : ℝ) ^ k - 1) / 3) * ((2 : ℝ) ^ n)⁻¹ * frobSq A) := by
  let Ranks : Set ℕ := {m | ∃ (c : Fin m → ℂ) (C : Fin m → Op n), (∀ i, IsCliffordUnitary (C i)) ∧ A = ∑ i, c i • C i}
  have hne : Ranks.Nonempty := exists_clifford_decomp A
  let t := cliffRank A
  have htmem : t ∈ Ranks := Nat.sInf_mem hne
  change ∃ (c : Fin t → ℂ) (C : Fin t → Op n), (∀ i, IsCliffordUnitary (C i)) ∧ A = ∑ i, c i • C i at htmem
  obtain ⟨c, C, hC, hrepr⟩ := htmem
  let s : Fin t → QState (n+n) := fun i => choi (C i)
  have hsM (i : Fin t) : IsMaxEntStab (s i) :=
    ((section_4_1_eq_4_3 n).1 _).mpr ⟨C i, hC i, rfl⟩
  have hcost (i : Fin t) : lamM (s i)^2 ≤ (2 : ℝ)^0 := by
    simpa using pow_le_pow_left₀ (lamM_nonneg _) (lamM_isMaxEnt_le_one (hsM i)) 2
  have hs (i : Fin t) : IsStabilizerState (s i) := (hsM i).1
  have hsum : choi A = ∑ i, c i • s i := by
    rw [hrepr, choi_sum]
    simp_rw [choi_smul, s]
  have hn : 0 ≤ normSq (choi A) := normSq_nonneg _
  have hc : lamM (choi A) = lamC A := (section_4_1_eq_4_3 n).2 A
  constructor
  · intro hK r hr hrK
    have hf := weighted_block_bound k r hK hr hrK t hA 0 c s hs hcost
    rw [← hsum, hc, pow_zero, one_mul] at hf
    have hmono := geometricFactor_mono (Nat.succ_le_succ (Nat.div_le_div_right (c := r) hA))
    calc lamC A ^ 2 ≤ (2 * (k : ℝ)) ^ (4*r) * geometricFactor (k/r+1) * normSq (choi A) :=
          hf.trans (by gcongr)
      _ = _ := by rw [normSq_choi]; unfold geometricFactor; ring
  · intro _
    have hf := weighted_single_bound t 0 c s hs hcost
    rw [← hsum, hc, pow_zero, one_mul] at hf
    calc lamC A ^ 2 ≤ geometricFactor k * normSq (choi A) :=
          hf.trans (mul_le_mul_of_nonneg_right (geometricFactor_mono hA) hn)
      _ = _ := by rw [normSq_choi]; unfold geometricFactor; ring

end StabExtentRank

open Matrix StabilizerRank StabExtentRank

private theorem lamC_eq_zero_of_cliffRank_eq_zero {n : ℕ} (A : Op n) (hA : cliffRank A = 0) :
    lamC A = 0 := by
  let ranks : Set ℕ := {m | ∃ (c : Fin m → ℂ) (C : Fin m → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j}
  let costs : Set ℝ := {s | ∃ (m : ℕ) (c : Fin m → ℂ) (C : Fin m → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j ∧ s = ∑ j, ‖c j‖}
  change sInf ranks = 0 at hA
  change sInf costs = 0
  by_cases hex : ranks.Nonempty
  · have hzero : (0 : ℕ) ∈ ranks := hA ▸ Nat.sInf_mem hex
    obtain ⟨c, C, hC, hsum⟩ := hzero
    have hmem : (0 : ℝ) ∈ costs := ⟨0, c, C, hC, hsum, by simp⟩
    have hcost : ∀ s ∈ costs, 0 ≤ s := by
      rintro s ⟨m, c', C', hC', hsum', rfl⟩
      positivity
    exact le_antisymm (csInf_le ⟨0, hcost⟩ hmem) (Real.sInf_nonneg hcost)
  · have hempty : costs = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨m, c, C, hC, hsum, hcost⟩
      exact hex ⟨m, c, C, hC, hsum⟩
    rw [hempty, Real.sInf_empty]

private theorem four_pow_eq_two_rpow (m : ℕ) : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) := by
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  norm_num

private theorem finite_factors (k : ℕ) (hk : 0 < k) :
    ((4 : ℝ) ^ k - 1) / 3 ≤ boundB k ∨
      ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧
        (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) ≤ boundB k := by
  let L : ℝ := Real.logb 2 (2 * (k : ℝ))
  let S : ℝ := Real.sqrt ((k : ℝ) * L)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ L := by
    change 1 ≤ Real.logb 2 (2 * (k : ℝ))
    rw [← Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hLpos : 0 < L := by linarith
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = (k : ℝ) * L := Real.sq_sqrt (by positivity)
  have hB : boundB k = (2 : ℝ) ^ (12 * S) := by simp [boundB, hk.ne', L, S]
  by_cases hsmall : (k : ℝ) ≤ 8 * L
  · left
    have hsq : (k : ℝ) ^ 2 ≤ (3 * S) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (k : ℝ))]
    have hle : (k : ℝ) ≤ 3 * S := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc
      ((4 : ℝ) ^ k - 1) / 3 ≤ (4 : ℝ) ^ k := by linarith [pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) k]
      _ = (2 : ℝ) ^ (2 * (k : ℝ)) := four_pow_eq_two_rpow k
      _ ≤ boundB k := by
        rw [hB]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · right
    have hlarge : 8 * L < (k : ℝ) := lt_of_not_ge hsmall
    let x : ℝ := Real.sqrt ((k : ℝ) / L)
    let r : ℕ := ⌈x⌉₊
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = (k : ℝ) / L := Real.sq_sqrt (by positivity)
    have hxx : x * x * L = (k : ℝ) := by
      rw [← pow_two, hxsq, div_mul_cancel₀ _ hLpos.ne']
    have hxL : x * L = S := by
      apply (sq_eq_sq₀ (by positivity) hS).mp
      rw [hSsq]
      calc
        (x * L) ^ 2 = (x * x * L) * L := by ring
        _ = (k : ℝ) * L := by rw [hxx]
    have hx2 : 1 < x := by
      by_contra! hx1
      have hsquare : x ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hx zero_le_one).mpr hx1
      nlinarith [mul_le_mul_of_nonneg_right hsquare hLpos.le]
    have hr2 : 2 ≤ r := by
      apply Nat.add_one_le_iff.mpr
      exact Nat.lt_ceil.mpr (by simpa using hx2)
    have hxk : x ≤ (k : ℝ) := by
      apply (sq_le_sq₀ hx (by positivity)).mp
      rw [hxsq]
      apply (div_le_iff₀ hLpos).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (by positivity : 0 ≤ (k : ℝ)),
        mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0 ≤ (k : ℝ) ^ 2)]
    have hrk : r ≤ k := Nat.ceil_le.mpr hxk
    have hrx : x ≤ (r : ℝ) := Nat.le_ceil x
    have hrx' : (r : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
    have hSL : L ≤ S := hxL ▸ (by nlinarith [mul_nonneg (sub_nonneg.mpr hx2.le) hLpos.le])
    have hdiv : ((k / r : ℕ) : ℝ) ≤ S := by
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hmul : ((k / r : ℕ) : ℝ) * r ≤ (k : ℝ) := by exact_mod_cast k.div_mul_le_self r
      apply le_of_mul_le_mul_right (hmul.trans ?_) hrpos
      calc
        (k : ℝ) = x * S := by rw [← hxL, ← hxx]; ring
        _ ≤ S * r := by rw [mul_comm S]; gcongr
    have hexponent : 4 * (r : ℝ) * L + 2 * (((k / r : ℕ) : ℝ) + 1) ≤ 12 * S := by
      have hrL := mul_le_mul_of_nonneg_right hrx' hLpos.le
      linarith only [hrL, hdiv, hSL, hL, hxL]
    refine ⟨r, hr2, hrk, ?_⟩
    have hbase : (2 : ℝ) ^ L = 2 * (k : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hleft : (2 * (k : ℝ)) ^ (4 * r) = (2 : ℝ) ^ (4 * (r : ℝ) * L) := by
      rw [← hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      push_cast
      ring_nf
    calc
      (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) ≤
          (2 * (k : ℝ)) ^ (4 * r) * (4 : ℝ) ^ (k / r + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (k / r + 1)]
      _ = (2 : ℝ) ^ (4 * (r : ℝ) * L + 2 * (((k / r : ℕ) : ℝ) + 1)) := by
        rw [hleft, four_pow_eq_two_rpow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        push_cast
        ring_nf
      _ ≤ boundB k := by
        rw [hB]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

theorem solution (n k : ℕ) (A : Op n) (hA : cliffRank A ≤ k) :
    lamC A ^ 2 ≤ boundB k * ((2 : ℝ) ^ n)⁻¹ * frobSq A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lamC_eq_zero_of_cliffRank_eq_zero A (Nat.le_zero.mp hA)]
    simp [boundB]
  have hfrob : 0 ≤ frobSq A := by unfold frobSq; positivity
  obtain ⟨hblock, hsingle⟩ := StabExtentRank.clifford_finite_bound n k A hA
  rcases finite_factors k hk with hsmall | ⟨r, hr, hrk, hlarge⟩
  · exact (hsingle hk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (by positivity)) hfrob)
  · exact (hblock (hr.trans hrk) r hr hrk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge (by positivity)) hfrob)
