-- Prove2me | Theorems.hex_24.hex_0b.Thm_GlobalTheory_UPel_HT_EtLev_HeckeLev_act_natCast
-- name    : GlobalTheory.UPel.HT.EtLev.HeckeLev.act_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:08.517482+00:00
-- url     : https://prove2.me/theorems/240bfead-ea9d-540f-8fdd-aa66dbf10fc2
-- title:
--   Hecke Lev: act nat Cast
-- statement:
--   The Hecke Lev construction uses the act nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckePreservesEtaleLevel.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckePreservesEtaleLevel.lean#L29-L37

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_dd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePreservesEtaleLevel
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_PrincipalDatum_act_natCast
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.EtLev.HeckeLev
variable {S : Scheme.{0}}
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem GlobalTheory.UPel.HT.EtLev.HeckeLev.act_natCast {A : Over S} [GrpObj A] (act : OActN D.O A) (n : ℕ) :
    act.act (n : D.O) = (𝟙 A) ^ n := by sorry
