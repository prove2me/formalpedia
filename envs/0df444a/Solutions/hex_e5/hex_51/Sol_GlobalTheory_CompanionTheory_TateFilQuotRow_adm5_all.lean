-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateFilQuotRow.adm5_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:14:41.00995+00:00
-- url     : https://prove2.me/submissions/dece053c-be0a-4717-976f-a286e4c649e0

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDeRhamFiltrationQuotientInvariants
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecords
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_TateFilQuot_tate_fil_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFilQuotRow
namespace GlobalTheory.CompanionTheory.TateFilQuotRow
theorem _root_.solution : ∀ D : D7, LocalSituation.adm5 D := GlobalTheory.TateFilQuot.tate_fil_quot
end GlobalTheory.CompanionTheory.TateFilQuotRow
