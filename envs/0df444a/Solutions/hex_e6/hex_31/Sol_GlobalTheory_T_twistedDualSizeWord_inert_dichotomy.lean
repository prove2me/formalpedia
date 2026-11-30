-- Prove2me | solution 1 for GlobalTheory.T.twistedDualSizeWord_inert_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:32.758307+00:00
-- url     : https://prove2.me/submissions/bcd65168-dd32-488f-afcc-760daa345db0

import Mathlib
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordInertDichotomy
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_88.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordInertDichotomyStatement
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_HTW_Rec_recWord_dichotomy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) {n : ℕ} (g : ZMod n → D.R.GG) (ψ : D.R.GG) (l : ℕ), Roomy L C → IsOrbit g ψ → 11 ≤ l → ψ.1.2 = -1 → WordsNT (recWord L j ε g) ∨ ∃ d, WordsAT l (recWord L j ε g) d := by
  first | exact @GlobalTheory.HTW.Rec.recWord_dichotomy | exact GlobalTheory.HTW.Rec.recWord_dichotomy | (intros; apply GlobalTheory.HTW.Rec.recWord_dichotomy <;> assumption)
end _root_.GlobalTheory.T
