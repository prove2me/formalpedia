-- Prove2me | solution 2 for GlobalTheory.T.localSituation_adm6_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:03:37.025585+00:00
-- url     : https://prove2.me/submissions/d6c35416-cc07-49e8-b4a9-5eec3606b587

import Mathlib
import Definitions.hex_74.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAll
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAllStatement
import Theorems.hex_b1.hex_00.Thm_GlobalTheory_FundCont_fundamentalExactSequence_continuity_all_theories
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
theorem _root_.solution : ∀ D : D7, LocalSituation.adm6 D := by
  first
  | exact (fun D => (GlobalTheory.FundCont.fundamentalExactSequence_continuity_all_theories D))
  | (intros; exact (fun D => (GlobalTheory.FundCont.fundamentalExactSequence_continuity_all_theories D)))
  | (apply GlobalTheory.FundCont.fundamentalExactSequence_continuity_all_theories <;> first | assumption | infer_instance)
