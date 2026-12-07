-- Prove2me | Theorems.hex_14.hex_72.Thm_GlobalTheory_ThetaRR_HodgeDens_leviForm_log_det
-- name    : GlobalTheory.ThetaRR.HodgeDens.leviForm_log_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:22.185142+00:00
-- url     : https://prove2.me/theorems/1472001c-c65c-5dad-8273-173899e40822
-- title:
--   Hodge Dens: levi Form log det
-- statement:
--   The Hodge Dens construction uses the levi Form log det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernDensitySiegelPeriod.lean#L85-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernDensitySiegelPeriod.lean#L85-L105

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_7a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensitySiegelPeriod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR GlobalTheory.HermFrame
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart cov per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.ThetaRR GlobalTheory.ThetaRR.HodgeDens
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {τ C : E → Matrix (Fin g) (Fin g) ℂ} {z : E}

theorem GlobalTheory.ThetaRR.HodgeDens.leviForm_log_det (h : ∀ a b, ContDiffAt ℂ 2 (fun x => τ x a b) z)
    (hu : IsUnit (imPart τ z).det) (hC : ∀ a b, ContDiffAt ℂ 2 (fun x => C x a b) z)
    (hh : ∀ᶠ x in 𝓝 z, (chg (C x) ((2 : ℂ) • imPart τ x)).IsHermitian)
    (hG : IsUnit (chg (C z) ((2 : ℂ) • imPart τ z)).det) (ξ : E) :
    -leviForm (fun x => Real.log (chg (C x) ((2 : ℂ) • imPart τ x)).det.re) z ξ ξ =
      (1 / 4) * ((imPart τ z)⁻¹ * mdel τ z ξ * (imPart τ z)⁻¹ * (mdel τ z ξ).map star).trace := by sorry
