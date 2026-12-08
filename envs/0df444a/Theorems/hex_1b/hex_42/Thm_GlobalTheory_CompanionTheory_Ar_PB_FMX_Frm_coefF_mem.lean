-- Prove2me | Theorems.hex_1b.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_coefF_mem
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.coefF_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:35:52.458541+00:00
-- url     : https://prove2.me/theorems/1b4225d1-b5ef-5cde-a794-cac9fe01b91c
-- title:
--   Frm: coef F mem
-- statement:
--   The Frm construction uses the coef F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeRegular.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeRegular.lean#L31-L40

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_16.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegularStatement
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Definitions.hex_46.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfMatrixIdentityStatement
import Definitions.hex_c5.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProductStatement
import Definitions.hex_22.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinorsStatement
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactorsStatement
import Definitions.hex_98.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPowStatement
import Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.coefF_mem (R : Subring Ω) (C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
    (hC : ∀ s j l, C s j l ∈ R) (r : Σ k, idx (p := p) (q := q) J₀ n k) (I : Finset (Fin (p + q))) :
    coefF C r I ∈ R := by sorry
