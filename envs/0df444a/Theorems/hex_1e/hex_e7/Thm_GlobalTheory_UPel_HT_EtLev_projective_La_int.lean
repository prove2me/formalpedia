-- Prove2me | Theorems.hex_1e.hex_e7.Thm_GlobalTheory_UPel_HT_EtLev_projective_La_int
-- name    : GlobalTheory.UPel.HT.EtLev.projective_La_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:53.724713+00:00
-- url     : https://prove2.me/theorems/1ee7c215-1923-466f-a42a-3915d2e82ed2
-- title:
--   Et Lev: projective La int
-- statement:
--   The Et Lev construction uses the projective La int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ObjMapComp.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ObjMapComp.lean#L12-L40

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
import Definitions.hex_5d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.EtLev.projective_La_int (D : Datum p) :
    letI : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O)
    Module.Projective (𝓞 D.F) D.La := by sorry
