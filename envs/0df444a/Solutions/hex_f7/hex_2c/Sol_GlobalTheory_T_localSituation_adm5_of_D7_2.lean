-- Prove2me | solution 2 for GlobalTheory.T.localSituation_adm5_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:28:43.065262+00:00
-- url     : https://prove2.me/submissions/154a57da-b6fc-43ab-9edf-c53ba36d3156

import Mathlib
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecords
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecordsStatement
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
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ D : D7, LocalSituation.adm5 D := by
  first
  | exact (fun D => (GlobalTheory.TateFilQuot.tate_fil_quot D))
  | (intros; exact (fun D => (GlobalTheory.TateFilQuot.tate_fil_quot D)))
  | (apply GlobalTheory.TateFilQuot.tate_fil_quot <;> first | assumption | infer_instance)
