-- Prove2me | solution 1 for PI.PairCorankPos.W.linIndep
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:56:02.728325+00:00
-- url     : https://prove2.me/submissions/82cc4d36-558e-4174-b396-a092996bf7b3

import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
open Matrix

section
variable {E : Type} [Field E] [StarRing E]

theorem aux_last {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E) (x : E)
    (h : Z *ᵥ v = Pi.single (Fin.last r) x) :
    det Z * v (Fin.last r) = det (Z.submatrix Fin.castSucc Fin.castSucc) * x := by
  have h1 : Z.adjugate *ᵥ (Z *ᵥ v) = det Z • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 (Fin.last r)
  rw [h, Matrix.mulVec_single] at h2
  have e0 : (MulOpposite.op x • Z.adjugate.col (Fin.last r)) (Fin.last r) = Z.adjugate (Fin.last r) (Fin.last r) * x := rfl
  have e1 : (Z.det • v) (Fin.last r) = Z.det * v (Fin.last r) := rfl
  rw [e0, e1] at h2
  rw [← h2]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
  have : ((-1 : E)) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
  rw [this, one_mul]

theorem aux_vz {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E)
    (h : Z *ᵥ v = 0) (hl : v (Fin.last r) = 0)
    (hd : det Z ≠ 0 ∨ det (Z.submatrix Fin.castSucc Fin.castSucc) ≠ 0) : v = 0 := by
  rcases hd with hd | hd
  · exact Matrix.eq_zero_of_mulVec_eq_zero hd h
  · have h1 : (Z.submatrix Fin.castSucc Fin.castSucc) *ᵥ (v ∘ Fin.castSucc) = 0 := by
      funext i
      have := congrFun h i.castSucc
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      rw [Fin.sum_univ_castSucc, hl, mul_zero, add_zero] at this
      exact this
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hd h1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · exact hl
    · intro i; exact congrFun h2 i

theorem aux_key {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c c' : Fin (r + 1) → E)
    (h1 : Z *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)))
    (h2 : Zᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)))
    (hG : det Z * star (det Z) - T * T' * (det (Z.submatrix Fin.castSucc Fin.castSucc) *
      star (det (Z.submatrix Fin.castSucc Fin.castSucc))) ≠ 0) : c = 0 ∧ c' = 0 := by
  have a := aux_last Z c' _ h1
  have b := aux_last Zᴴ c _ h2
  rw [Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose] at b
  set D := det Z with hD
  set M := det (Z.submatrix Fin.castSucc Fin.castSucc) with hM
  have e1 : c (Fin.last r) = 0 := by
    have : (D * star D - T * T' * (M * star M)) * c (Fin.last r) = 0 := by
      linear_combination D * b + T' * star M * a
    exact (mul_eq_zero.mp this).resolve_left hG
  have e2 : c' (Fin.last r) = 0 := by
    have : (D * star D - T * T' * (M * star M)) * c' (Fin.last r) = 0 := by
      linear_combination star D * a + T * M * b
    exact (mul_eq_zero.mp this).resolve_left hG
  have hd : D ≠ 0 ∨ M ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hG
    rw [hc.1, hc.2]; ring
  rw [e1, mul_zero, Pi.single_zero] at h1
  rw [e2, mul_zero, Pi.single_zero] at h2
  refine ⟨aux_vz Zᴴ c h2 e1 ?_, aux_vz Z c' h1 e2 hd⟩
  rcases hd with hd | hd
  · left; rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hd
  · right; rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]; exact star_ne_zero.mpr hd
end

section
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem aux_symm (x y : S.V) : star (S.hT x y) = S.hT y x := S.herm.eq x y

theorem aux_gram {T : E} (F : FlagG S r T) (a a' : Fin (r + 1)) :
    S.hT (F.fvec a) (F.fvec a') = if a = Fin.last r ∧ a' = Fin.last r then -T else 0 := by
  unfold Formalism.MainNotions.S.FlagG.fvec
  induction a using Fin.lastCases with
  | last =>
    induction a' using Fin.lastCases with
    | last => rw [Fin.snoc_last, F.z_norm]; simp
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (fun h => Fin.castSucc_ne_last j h.2), ← aux_symm, F.z_orth, star_zero]
  | cast i =>
    rw [if_neg (fun h => Fin.castSucc_ne_last i h.1), Fin.snoc_castSucc]
    induction a' using Fin.lastCases with
    | last => rw [Fin.snoc_last, F.z_orth]
    | cast j => rw [Fin.snoc_castSucc, F.e_iso]

theorem aux_self {T : E} (F : FlagG S r T) (c : Fin (r + 1) → E) (a : Fin (r + 1)) :
    ∑ a', c a' * S.hT (F.fvec a) (F.fvec a') =
      (Pi.single (Fin.last r) (-T * c (Fin.last r)) : Fin (r + 1) → E) a := by
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [aux_gram]
    by_cases h : a = Fin.last r
    · subst h; rw [if_pos ⟨rfl, rfl⟩, Pi.single_eq_same]; ring
    · rw [if_neg (fun hh => h hh.1), Pi.single_eq_of_ne h, mul_zero]
  · intro b _ hb
    rw [aux_gram, if_neg (fun hh => hb hh.2), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end

section
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem aux_coeffs {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (c c' : Fin (r + 1) → E)
    (w : S.V) (hw : w = ∑ a, c a • F.fvec a + ∑ b, c' b • F'.fvec b)
    (h1 : ∀ a, S.hT (F.fvec a) w = 0) (h2 : ∀ b, S.hT (F'.fvec b) w = 0)
    (hG : Gflag F F' ≠ 0) : c = 0 ∧ c' = 0 := by
  have hZ : ∀ a b, Zhat F F' a b = S.hT (F.fvec a) (F'.fvec b) := fun a b => rfl
  have hG' : det (Zhat F F') * star (det (Zhat F F')) - T * T' * (det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc) *
      star (det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc))) ≠ 0 := by
    have e1 : Dl F F' (r + 1) = det (Zhat F F') := by
      unfold Formalism.MainNotions.S.Dl Formalism.MainNotions.S.leadMinorE
      rw [dif_pos (le_refl _)]
      exact congrArg det (Matrix.ext fun i j => rfl)
    have e2 : Dl F F' r = det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc) := by
      unfold Formalism.MainNotions.S.Dl Formalism.MainNotions.S.leadMinorE
      rw [dif_pos (Nat.le_succ r)]
      exact congrArg det (Matrix.ext fun i j => rfl)
    unfold Formalism.MainNotions.S.Gflag at hG
    rwa [e1, e2] at hG
  refine aux_key (Zhat F F') T T' c c' ?_ ?_ hG'
  · funext a
    have h := h1 a
    rw [hw, map_add, map_sum, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [aux_self F c a] at h
    have e : (Zhat F F' *ᵥ c') a = ∑ b, c' b * S.hT (F.fvec a) (F'.fvec b) := by
      simp only [Matrix.mulVec, dotProduct, hZ]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e, eq_neg_of_add_eq_zero_right h]
    by_cases ha : a = Fin.last r
    · subst ha; rw [Pi.single_eq_same, Pi.single_eq_same]; ring
    · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, neg_zero]
  · funext b
    have h := h2 b
    rw [hw, map_add, map_sum, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [aux_self F' c' b] at h
    have e : ((Zhat F F')ᴴ *ᵥ c) b = ∑ a, c a * S.hT (F'.fvec b) (F.fvec a) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hZ, aux_symm]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e, eq_neg_of_add_eq_zero_left h]
    by_cases hb : b = Fin.last r
    · subst hb; rw [Pi.single_eq_same, Pi.single_eq_same]; ring
    · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb, neg_zero]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem _root_.solution {S : HSpace E} {r : ℕ} {T T' : E} (F : FlagG S r T) (F' : FlagG S r T')
    (hG : Gflag F F' ≠ 0) : LinearIndependent E (Sum.elim F.fvec F'.fvec)  := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have h := aux_coeffs F F' (g ∘ Sum.inl) (g ∘ Sum.inr) 0 hg.symm (fun a => map_zero _) (fun a => map_zero _) hG
  rintro (i | i)
  · exact congrFun h.1 i
  · exact congrFun h.2 i

