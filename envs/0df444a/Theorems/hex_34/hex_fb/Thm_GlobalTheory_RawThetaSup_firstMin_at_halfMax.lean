-- Prove2me | Theorems.hex_34.hex_fb.Thm_GlobalTheory_RawThetaSup_firstMin_at_halfMax
-- name    : GlobalTheory.RawThetaSup.firstMin_at_halfMax
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:31.575613+00:00
-- url     : https://prove2.me/theorems/34fbda21-a1c3-505f-85ef-24eee6e9a70e
-- title:
--   Raw Theta Sup: first Min at half Max
-- statement:
--   The Raw Theta Sup construction uses the first Min at half Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L111-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L111-L169

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_38.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevel
import Definitions.hex_2d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFrameSumPositive
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_d3.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankRieszBounds
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UnitaryDatumNumbersForSupBounds
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMinAtHalfMax
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RawThetaSup
variable {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
  {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r}

theorem GlobalTheory.RawThetaSup.firstMin_at_halfMax (hLw : Laws D j Xo c U dict) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) (k : (U σ).Comp)
    (la : Wt ((U σ).X k).Ψ D.R.r) {w : ℝ} (hw0 : 0 < w) (hw : (∑ τ, ((U σ).X k).spread la τ) ≤ w)
    (hχ : ∀ γ ∈ ((U σ).X k).Γ, ((U σ).X k).χ la γ = 1) {P : Frame ((U σ).X k).Ψ D.R.r → ℂ}
    (hP : P ∈ ((U σ).X k).SS la) {z0 : Frame ((U σ).X k).Ψ D.R.r} (hz0 : z0 ∈ ((U σ).X k).dom)
    (hhalf : ∀ x ∈ ((U σ).X k).dom, ((U σ).X k).pnorm la P x ≤ 2 * ((U σ).X k).pnorm la P z0)
    (hpos : 0 < ((U σ).X k).pnorm la P z0) :
    2 * epsLev D.host.E D.host.d l.M w / rdE D.host.E ^ 2 ≤ ((U σ).X k).firstMinimumSq z0 := by sorry
