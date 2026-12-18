-- Prove2me | Theorems.hex_1f.hex_a2.Thm_GlobalTheory_UPoinc_SetupAt_exists_uSetup_regular_at
-- name    : GlobalTheory.UPoinc.SetupAt.exists_uSetup_regular_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:38:25.594809+00:00
-- url     : https://prove2.me/theorems/1fa21ff2-e4d8-5c24-832b-4df6a139a7cd
-- title:
--   Setup At: exists u Setup regular at
-- statement:
--   The Setup At construction uses the exists u Setup regular at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSetupRegularOverModuliPoint.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSetupRegularOverModuliPoint.lean#L25-L26

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemGenericPointsMemClosure
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupRegularOverModuliPoint
import Theorems.hex_a2.hex_1d.Thm_GlobalTheory_UPoinc_exists_uSetup_regular_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.SetupAt

theorem GlobalTheory.UPoinc.SetupAt.exists_uSetup_regular_at : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (x : Xo.XF c), ∃ (X' : USetup C) (w : X'.M.Z), X'.π w = C.i x ∧ X'.S.R ≤ X'.M.O w := by sorry
