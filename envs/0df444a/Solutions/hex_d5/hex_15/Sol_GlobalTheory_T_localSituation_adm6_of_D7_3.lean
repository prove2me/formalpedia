-- Prove2me | solution 3 for GlobalTheory.T.localSituation_adm6_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:36.632161+00:00
-- url     : https://prove2.me/submissions/fee6156c-75a7-4000-b988-19326aff3e46

import Mathlib
import Definitions.hex_74.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAll
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAllStatement
import Theorems.hex_2e.hex_26.Thm_GlobalTheory_CompanionTheory_AdmSix_adm6_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, LocalSituation.adm6 D := by
  first | exact @GlobalTheory.CompanionTheory.AdmSix.adm6_all | exact GlobalTheory.CompanionTheory.AdmSix.adm6_all | (intros; apply GlobalTheory.CompanionTheory.AdmSix.adm6_all <;> assumption)
end _root_.GlobalTheory.T
