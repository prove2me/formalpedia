-- Prove2me | solution 1 for GlobalTheory.T.blochKato_dimension_rightExact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:38:21.404952+00:00
-- url     : https://prove2.me/submissions/53bd288f-f930-4b76-8bd8-cefc62feb09c

import Mathlib
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_36.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExactStatement
import Theorems.hex_ac.hex_b1.Thm_GlobalTheory_CompanionTheory_BKDim_bkADim_and_bkARightExact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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
theorem solution : ∀ D : D7, LocalSituation.adm5 D → LocalSituation.adm6 D → LocalSituation.adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), LocalSituation.bkADim ((D.loc l).PD K) ∧ LocalSituation.bkARightExact ((D.loc l).PD K) := by
  first | exact @GlobalTheory.CompanionTheory.BKDim.bkADim_and_bkARightExact | exact GlobalTheory.CompanionTheory.BKDim.bkADim_and_bkARightExact | (intros; apply GlobalTheory.CompanionTheory.BKDim.bkADim_and_bkARightExact <;> assumption)
