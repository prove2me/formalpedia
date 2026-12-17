-- Prove2me | Theorems.hex_20.hex_7a.Thm_GlobalTheory_Mean4O_Setup_Core_referenceMetric_mul_dual_eq_one
-- name    : GlobalTheory.Mean4O.Setup.Core.referenceMetric_mul_dual_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:53.973809+00:00
-- url     : https://prove2.me/theorems/207a7da5-aca9-535a-aa99-453113cb4a8e
-- title:
--   Core: reference Metric mul dual eq one
-- statement:
--   The Core construction uses the reference Metric mul dual eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L132-L138

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)
open GlobalTheory.Mean4O.Setup.Core
variable {O} (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ)
include h

theorem GlobalTheory.Mean4O.Setup.Core.referenceMetric_mul_dual_eq_one (n : Letter O.S.Dw → ℤ) {z : Pts (O.var c) σ} {f : (O.var c).Fn}
    (hf : (divOf (O.Φ.C c) n).GeneratesAt (under z) f) :
    (cxSt _).pn _ σ _ (O.met.h0 c σ n) ((cxSt _).cx _ σ f) z *
      (cxSt _).pn _ σ _ (O.met.h0 c σ (-n)) ((cxSt _).cx _ σ f⁻¹) z = 1 := by sorry
