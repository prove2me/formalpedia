-- Prove2me | Theorems.hex_1b.hex_ec.Thm_GlobalTheory_SecDivision_chart_dvd
-- name    : GlobalTheory.SecDivision.chart_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:07:19.649927+00:00
-- url     : https://prove2.me/theorems/1bec628b-a4bb-55d6-b1ea-b77753b48124
-- title:
--   Sec Division: chart dvd
-- statement:
--   The Sec Division construction uses the chart dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionQuotientOfContinuousReading.lean#L125-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionQuotientOfContinuousReading.lean#L125-L197

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotient
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfForallAlgHom
import Definitions.hex_2d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReading
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.SecDivision
open NumberField Topology Filter
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.GenericFrames GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.CompHt GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.SecDivision.chart_dvd (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) {h : GenFrEx Xo c} (C : FChart h)
    {e e' : Ix Dw → ℤ} {f g : Rul Xo c} (hf : f ∈ secZ Xo c e) (hg : g ∈ secZ Xo c e') (q : FDSec U.X)
    (hq : ∀ k, ContinuousOn (q k) (U.X k).dom)
    (hfg : ∀ z ∈ framesOn U C.Z, rdU U g z.1 z.2 = q z.1 z.2 * rdU U f z.1 z.2) {a b : C.R} (ha0 : a ≠ 0)
    (ha : ∀ (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)), FrMap ψ C.y z → evR Xo c f z = ψ a)
    (hb : ∀ (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)), FrMap ψ C.y z → evR Xo c g z = ψ b) : a ∣ b := by sorry
