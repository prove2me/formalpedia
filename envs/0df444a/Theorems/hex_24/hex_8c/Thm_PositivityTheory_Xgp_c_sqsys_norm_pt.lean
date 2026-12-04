-- Prove2me | Theorems.hex_24.hex_8c.Thm_PositivityTheory_Xgp_c_sqsys_norm_pt
-- name    : PositivityTheory.Xgp.c_sqsys.norm_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:35.192578+00:00
-- url     : https://prove2.me/theorems/248c0461-8837-58b5-a4ff-739a5404e9f0
-- title:
--   c sqsys: norm pt
-- statement:
--   The c sqsys construction uses the norm pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L196-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L196-L302

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d}
  {Cv : FlagCover M' M} {τ : Ψ} {a b : Fin N} {k₀' : K'} {ca cb : Fin N}

theorem PositivityTheory.Xgp.c_sqsys.norm_pt (CR : CovReal FA Cv) (S' : Sw M' τ a b k₀' ca cb) (hy' : IsArithVar (mCoordIdeal y') (d + 2))
    {g h : MRing fun o : Option K' => ι' (o.getD k₀')} {dg dh : Option K' → ℕ} (hg : IsMultiHomog g dg)
    (hh : IsMultiHomog h dh) (hxi : ∑ p, xiCoef τ a p * (CR.Re.ref p).a k₀' = -2)
    (hdeg : ∀ o : Option K', (dg o : ℤ) - dh o =
      o.elim 1 fun k => -(∑ p, xiCoef τ a p * (CR.Re.ref p).a k) - if k₀' = k then 1 else 0)
    (LC : ∀ z ∈ mcPts (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)), ∀ F, M'.IsFrame F →
      M'.GoodAt F (mCoordIdeal (basePart M'.blk (fstPt k₀' z))) → ∀ (hm : Matrix (Fin N) (Fin N) ℂ) (t : ℂ),
      IsBlockDiag j hm → hm.det ≠ 0 → (∀ i, M'.ExactAt F (τ, i) (fstPt k₀' z) hm) →
      M'.ExactAt F (τ, a) (sndPt k₀' z) (hm * (1 + Matrix.single cb ca t)) →
      eval z (map (Int.castRingHom ℂ) g) = t * (∏ i : Fin N, (if IsProperStep N j i then 1 else
        valAt M'.x (F.υ (τ, i)) (basePart M'.blk (fstPt k₀' z)) * mfac j a i hm) ^ xiCoef τ a (τ, i)) *
        eval z (map (Int.castRingHom ℂ) h))
    {z : (Σ o : Option K', ι' (o.getD k₀')) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)))
    (g0 : eval z (map (Int.castRingHom ℂ) g) ≠ 0) (h0 : eval z (map (Int.castRingHom ℂ) h) ≠ 0)
    {w₀ w₁ : (Σ k, ι k) → ℂ} (hw₀ : w₀ ∈ mcPts (mCoordIdeal y)) (hw₁ : w₁ ∈ mcPts (mCoordIdeal y))
    (i₀ : IsImg Cv (fstPt k₀' z) w₀) (i₁ : IsImg Cv (sndPt k₀' z) w₁) :
    ∃ (z₀ z₁ : (Σ k, ι k) → ℂ) (F : FrameData ι Ψ N M.Ω M.blk) (hm : Matrix (Fin N) (Fin N) ℂ) (t : ℂ),
      M.IsFrame F ∧ M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) ∧ SameOrbit z₀ w₀ ∧ SameOrbit z₁ w₁ ∧
      IsBlockDiag j hm ∧ hm.det ≠ 0 ∧ t ≠ 0 ∧ (∀ i, M.ExactAt F (τ, i) z₀ hm) ∧
      (∀ i, M.ExactAt F (τ, i) z₁ (hm * (1 + Matrix.single cb ca t))) ∧
      lognorm τ a k₀' g h CR.Re.ref z = normRhs M τ a F z₀ z₁ hm t := by sorry
