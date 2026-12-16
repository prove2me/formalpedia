-- Prove2me | Theorems.hex_3f.hex_0e.Thm_GlobalTheory_CompHS_FinFr_abs_eq_rpow
-- name    : GlobalTheory.CompHS.FinFr.abs_eq_rpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:12.129486+00:00
-- url     : https://prove2.me/theorems/3f0e4559-c4b8-53b4-a271-7b6540b415ea
-- title:
--   Fin Fr: abs eq rpow
-- statement:
--   The Fin Fr construction uses the abs eq rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WedgeNrmLeOfWedgeNormLe.lean#L321-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WedgeNrmLeOfWedgeNormLe.lean#L321-L337

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
open scoped ENNReal Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [NumberField K]
variable [Algebra c.F K] {y : FrPt Xo c K} {v : FinitePlace K} (F : FinFr y v)
open GlobalTheory.CompHS.FinFr

theorem GlobalTheory.CompHS.FinFr.abs_eq_rpow {p : ℕ} (hp : p ≠ 0) (h : (p : F.T.V) ∈ IsLocalRing.maximalIdeal F.T.V) {a : F.T.Fr} {w : ℝ}
    (hw : nval F.T.V (ramIdx F.T p) a = w) : F.abs a = v (p : K) ^ w ∧ v (p : K) < 1 := by sorry
