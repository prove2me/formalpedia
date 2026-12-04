-- Prove2me | Theorems.hex_3a.hex_53.Thm_GlobalTheory_UPel_HT_EtLev_HeckeLev_map_nsmul_pow
-- name    : GlobalTheory.UPel.HT.EtLev.HeckeLev.map_nsmul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:13.121217+00:00
-- url     : https://prove2.me/theorems/3a532063-1e85-535d-9e0a-a2dc09b0f48d
-- title:
--   Hecke Lev: map nsmul pow
-- statement:
--   The Hecke Lev construction uses the map nsmul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckePreservesEtaleLevel.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckePreservesEtaleLevel.lean#L39-L43

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_dd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePreservesEtaleLevel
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

theorem GlobalTheory.UPel.HT.EtLev.HeckeLev.map_nsmul_pow {A : Over S} [GrpObj A] (f : D.La → (𝟙_ (Over S) ⟶ A))
    (hadd : ∀ x y, f (x + y) = f x * f y) (h0 : f 0 = 1) (n : ℕ) (y : D.La) : f (n • y) = f y ^ n := by sorry
