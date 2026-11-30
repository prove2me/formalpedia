-- Prove2me | Theorems.hex_3f.hex_20.Thm_GlobalTheory_HTW_Rec_recWord_wordNum
-- name    : GlobalTheory.HTW.Rec.recWord_wordNum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:38.383238+00:00
-- url     : https://prove2.me/theorems/3f209727-3a76-454a-b1f8-4b29c0284d31
-- title:
--   Rec: rec Word word Num
-- statement:
--   The Rec construction uses the rec Word word Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordParams.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordParams.lean#L16-L34

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLePageHeight
import Definitions.hex_09.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PageWordSEtaM
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOrStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_69.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeParametersWindowEndsStatement
import Definitions.hex_0e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.recWord_wordNum : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) {n : ℕ}
    (g : ZMod n → D.R.GG) (ψ : D.R.GG), Roomy L C → IsOrbit g ψ → WordNum L (recWord L j ε g) := by sorry
