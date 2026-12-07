-- Prove2me | solution 1 for GlobalTheory.LatAtClosed.isCompact_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:57.131662+00:00
-- url     : https://prove2.me/submissions/554325ee-a87e-43a2-b6fe-0d09069c3d46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_LatAtClosed_continuous_liftV
import Theorems.hex_fc.hex_c0.Thm_GlobalTheory_LatAtClosed_isClosed_intAt
import Theorems.hex_54.hex_59.Thm_GlobalTheory_ThK_LocalOps_liftV_one_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LatAtClosed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LatAtClosed
theorem _root_.solution (v : Pl F) : IsCompact (intAt F v : Set (AF F)) := by
  refine ((PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v).image (continuous_liftV v)).of_isClosed_subset
    (isClosed_intAt v) ?_
  rintro a ⟨ha, ha'⟩
  refine ⟨evFin F v a, ha', ?_⟩
  rw [← GlobalTheory.ThK.LocalOps.liftV_one_mul]
  have := GlobalTheory.ThK.partFin_of_at (M := AF F) (v := v) ha
  exact this
end GlobalTheory.LatAtClosed
