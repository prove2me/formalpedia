-- Prove2me | Theorems.hex_02.hex_da.Thm_GlobalTheory_SlopeDesc_rdU_mem_holSub
-- name    : GlobalTheory.SlopeDesc.rdU_mem_holSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:20:12.203482+00:00
-- url     : https://prove2.me/theorems/02da8735-16ba-5cf2-b944-df2a8e7338a7
-- title:
--   Slope Desc: rd U mem hol Sub
-- statement:
--   The Slope Desc construction uses the rd U mem hol Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPnormEq.lean#L85-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPnormEq.lean#L85-L118

import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_La1sqEqOfUnXEq
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.SlopeDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.OrthoMetric GlobalTheory.SupFull GlobalTheory.CuspUnif GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.SlopeDesc.rdU_mem_holSub {U U' : Unf Xo c σ r} (hσ : GoodEmb c σ) (hU : IsUnf U) (hU' : IsUnf U')
    (hpq : 1 ≤ Dw.p + Dw.q) {xr : ℝ} (hξ : ∀ k (τ : E →+* ℂ), ‖τ (U.X k).ξ0‖ = xr)
    (hξ' : ∀ k (τ : E →+* ℂ), ‖τ (U'.X k).ξ0‖ = xr) {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ GlobalTheory.AllWt.secZ Xo c e)
    {la : ∀ k, FD.Wt (U.X k).Ψ r} {la' : ∀ k, FD.Wt (U'.X k).Ψ r}
    (hs' : ∀ k', (U'.X k').IsSec (la' k') (rdU U' f k'))
    (h : rdU U f ∈ holSub U.X la) : rdU U' f ∈ holSub U'.X la' := by sorry
