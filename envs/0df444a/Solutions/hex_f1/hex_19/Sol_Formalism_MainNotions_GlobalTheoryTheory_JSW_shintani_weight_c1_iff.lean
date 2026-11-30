-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSW.shintani_weight_c1_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:16:57.881922+00:00
-- url     : https://prove2.me/submissions/55e3cd55-6289-4f85-87ca-77c80393265b

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_fd.hex_3a.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_as_congr
import Theorems.hex_0d.hex_89.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onH_congr
import Theorems.hex_02.hex_3d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onH_swap
import Theorems.hex_51.hex_4f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onSD_iff
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.JSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain
open scoped TensorProduct ENNReal
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
namespace Formalism.MainNotions.GlobalTheoryTheory.JSW
theorem _root_.solution : StandardLattice.SW1c1 F E σ M J ↔ UnusedSlot34.SWc1 F E σ M J := by
  unfold StandardLattice.SW1c1 UnusedSlot34.SWc1
  refine forall_congr' fun n => imp_congr_right fun _ => forall_congr' fun T => forall_congr' fun hT =>
    imp_congr_right fun _ => forall_congr' fun d => forall_congr' fun b =>
    forall_congr' fun Φ => forall_congr' fun Φi => forall_congr' fun Φf => forall_congr' fun Φv =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  refine Iff.trans (as_congr fun ψ _ => onH_congr F E σ M J fun μ 𝓕 => onSD_iff F E σ M J ψ n _ _ _ _ _) ?_
  exact onH_swap F E σ M J
end Formalism.MainNotions.GlobalTheoryTheory.JSW
