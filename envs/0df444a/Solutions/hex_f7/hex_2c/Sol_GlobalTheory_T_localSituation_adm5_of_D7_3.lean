-- Prove2me | solution 3 for GlobalTheory.T.localSituation_adm5_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:28.418098+00:00
-- url     : https://prove2.me/submissions/8a764b50-d7f0-4737-9c1e-678ef38c5098

import Mathlib
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecords
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecordsStatement
import Theorems.hex_e5.hex_51.Thm_GlobalTheory_CompanionTheory_TateFilQuotRow_adm5_all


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
theorem _root_.solution : ∀ D : D7, LocalSituation.adm5 D := by
  first | exact @GlobalTheory.CompanionTheory.TateFilQuotRow.adm5_all | exact GlobalTheory.CompanionTheory.TateFilQuotRow.adm5_all | (intros; apply GlobalTheory.CompanionTheory.TateFilQuotRow.adm5_all <;> assumption)
end _root_.GlobalTheory.T
