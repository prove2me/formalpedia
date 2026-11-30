-- Prove2me | solution 1 for GlobalTheory.BridgeTie.localCoefficientCompatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:03:46.875996+00:00
-- url     : https://prove2.me/submissions/64b34ce1-6572-47fe-925a-579f58b5ac31

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
import Definitions.hex_3f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionComparisonAdmissibleEveryPlaceOver
import Theorems.hex_19.hex_e8.Thm_Formalism_MainNotions_N_coefficient_compatibility_of
import Theorems.hex_e1.hex_c7.Thm_GlobalTheory_bridge_degW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.BridgeTie
namespace GlobalTheory.BridgeTie
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i :=
  fun D i => coefficient_compatibility_of D i (fun w hw => GlobalTheory.bridge_degW D.nbr i w hw)
end GlobalTheory.BridgeTie
