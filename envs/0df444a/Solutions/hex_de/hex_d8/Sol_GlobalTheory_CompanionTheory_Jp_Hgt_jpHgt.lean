-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.jpHgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:43:23.132127+00:00
-- url     : https://prove2.me/submissions/cf9dea33-101d-4986-b980-09c06e099abe

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_ea.hex_8d.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_pM
import Theorems.hex_f5.hex_26.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_tauM
import Theorems.hex_2b.hex_4d.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution : JpHgt := by
  intro O L _ _ _ _ _ _ _ n ϖ hϖ w hw nv hnv h hh κ
  obtain ⟨hunit, hnw⟩ := hnv
  obtain ⟨a, b, κ₂, dd, u, hdet, heq⟩ :=
    GlobalTheory.CompanionTheory.Jp.Hgt.exists_decomp ϖ hϖ w hw κ
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le
    (Matrix.rank_le_width (GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ)))
  have hcorank : GlobalTheory.CompanionTheory.Jp.iD (GlobalTheory.CompanionTheory.Jp.resK κ) = t := by
    unfold GlobalTheory.CompanionTheory.Jp.iD
    omega
  have hu : nv (Units.map (algebraMap O L).toMonoidHom u) = 1 := hunit u
  set q : ℝ≥0 := (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) with hq_def
  set r := (GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ)).rank with hr_def
  have hq : q ≠ 0 := by
    rw [hq_def]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hDd : nv (Matrix.GeneralLinearGroup.det dd) = q⁻¹ ^ r := by
    rw [hdet, map_mul, hu, one_mul, map_pow, hnw]
  have hdetEq := congrArg Matrix.GeneralLinearGroup.det heq
  simp only [map_mul, map_inv, GlobalTheory.CompanionTheory.Jp.Hgt.det_tauM, GlobalTheory.CompanionTheory.Jp.Hgt.det_pM,
    GlobalTheory.CompanionTheory.Jp.inL, Matrix.GeneralLinearGroup.map_det] at hdetEq
  have hnvEq := congrArg nv hdetEq
  simp only [map_mul, map_inv, map_pow, hnw] at hnvEq
  erw [hunit, hunit] at hnvEq
  rw [one_mul, mul_one] at hnvEq
  rw [hDd, inv_pow, inv_inv, inv_pow, inv_inv] at hnvEq
  have hA : nv (Matrix.GeneralLinearGroup.det a) = q ^ t := by
    apply mul_right_cancel₀ (pow_ne_zero r hq)
    rw [← hnvEq, ht, pow_add, mul_comm]
  rw [heq, hh a dd⁻¹ b κ₂, map_inv, map_inv, hDd, hcorank, inv_pow, inv_inv, hA,
    div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq), ht]
  ring
end GlobalTheory.CompanionTheory.Jp.Hgt
