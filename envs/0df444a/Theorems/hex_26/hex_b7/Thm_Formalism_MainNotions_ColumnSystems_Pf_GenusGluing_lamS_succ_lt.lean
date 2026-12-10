-- Prove2me | Theorems.hex_26.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lamS_succ_lt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.lamS_succ_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:42:34.429876+00:00
-- url     : https://prove2.me/theorems/26b7b2ce-02e0-5bd8-9af8-54af3c9a57e3
-- title:
--   Genus Gluing: lam S succ lt
-- statement:
--   The Genus Gluing construction uses the lam S succ lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L25-L27

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.lamS_succ_lt (a : Fin (2 * segS X.TT j + 1)) (h : (a : ℕ) < 2 * segS X.TT j) :
    lamS X j a.succ = (topOdd X j ⟨(a : ℕ) / 2, by omega⟩, decide ((a : ℕ) % 2 = 0)) := by sorry
