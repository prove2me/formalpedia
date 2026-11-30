-- Prove2me | Theorems.hex_3a.hex_aa.Thm_GlobalTheory_FrameRelCheck_frBor_diag_unique
-- name    : GlobalTheory.FrameRelCheck.frBor_diag_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:00:54.572095+00:00
-- url     : https://prove2.me/theorems/3aaa3169-e216-4aa9-8b65-65e8c77c3f05
-- title:
--   Frame Rel Check: fr Bor diag unique
-- statement:
--   The Frame Rel Check construction uses the fr Bor diag unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FrBorDiagUnique.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FrBorDiagUnique.lean#L12-L48

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FrBorDiagUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.FrameRelCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.FrameRelCheck.frBor_diag_unique {S : Type} [CommRing S] [Algebra c.F S] (t t' : Ix Dw → Sˣ) (y y' : FrPt Xo c S)
    (h : FrBor t y y') (h' : FrBor t' y y') : t = t' := by sorry
