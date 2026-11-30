-- Prove2me | solution 1 for GlobalTheory.ClassCount.norm_h_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:37:55.641128+00:00
-- url     : https://prove2.me/submissions/6a0c78bf-763a-4060-ba33-48e64f098049

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_53.hex_29.Thm_GlobalTheory_ClassCount_exists_coord
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_ClassCount_emb_h
import Theorems.hex_a9.hex_96.Thm_GlobalTheory_ClassCount_isHermitian_map
import Theorems.hex_81.hex_dc.Thm_GlobalTheory_ClassCount_norm_dotProduct_le
import Theorems.hex_65.hex_76.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_exists_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
namespace GlobalTheory.ClassCount
theorem _root_.solution {S : HermForm K r} (hdet : S.G.det ≠ 0) (M : Majorant S) (σ : K →+* ℂ)
    (x y : Fin r → K) :
    ‖σ (S.h x y)‖ ≤ (hq (M.H σ) (embVec σ x) + hq (M.H σ) (embVec σ y)) / 2 := by
  obtain ⟨C, D, hC, hD, hCD⟩ := exists_coord (M.posDef σ) (isHermitian_map S σ)
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero σ).2 hdet)
    (M.major σ)
  rw [emb_h, ← hCD, ← hC, ← hD]
  exact norm_dotProduct_le _ _
end GlobalTheory.ClassCount
