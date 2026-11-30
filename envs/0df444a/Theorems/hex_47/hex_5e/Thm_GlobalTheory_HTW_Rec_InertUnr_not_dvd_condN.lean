-- Prove2me | Theorems.hex_47.hex_5e.Thm_GlobalTheory_HTW_Rec_InertUnr_not_dvd_condN
-- name    : GlobalTheory.HTW.Rec.InertUnr.not_dvd_condN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:47.383049+00:00
-- url     : https://prove2.me/theorems/475efffa-911b-5ddd-bee2-647803baef19
-- title:
--   Inert Unr: not dvd cond N
-- statement:
--   The Inert Unr construction uses the not dvd cond N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotDvdCondN.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotDvdCondN.lean#L212-L218

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N

theorem GlobalTheory.HTW.Rec.InertUnr.not_dvd_condN {D : D7} {p : ℕ} (h : InertUnr D p) (hp : p.Prime) : ¬ p ∣ D.host.condN := by sorry
