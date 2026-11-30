-- Prove2me | Theorems.hex_25.hex_b1.Thm_GlobalTheory_FieldSize_log_sizes_of_isRay_natCast
-- name    : GlobalTheory.FieldSize.log_sizes_of_isRay_natCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:30.733666+00:00
-- url     : https://prove2.me/theorems/25b168ba-ff17-49f9-acab-e8684c9a538f
-- title:
--   Field Size: log sizes of is Ray nat Cast
-- statement:
--   The Field Size construction uses the log sizes of is Ray nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeWeberRay.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeWeberRay.lean#L15-L53

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.log_sizes_of_isRay_natCast (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M]
    [NumberField M] [Algebra K M] [IsAbelianGalois K M] (h2 : Module.finrank ℚ K = 2) (n : ℕ) (hn : 0 < n)
    (hR : IsRay M (Ideal.span {(n : 𝓞 K)})) :
    Real.log (Module.finrank ℚ M) ≤ Real.log (8 * |(discr K : ℝ)|) + 2 * Real.log n ∧
      Real.log |((discr M : ℤ) : ℝ)| / Module.finrank ℚ M ≤
        Real.log (4 * |(discr K : ℝ)|) + Real.log |(discr K : ℝ)| / 2 + 3 * Real.log n := by sorry
