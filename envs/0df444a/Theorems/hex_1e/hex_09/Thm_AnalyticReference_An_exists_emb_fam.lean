-- Prove2me | Theorems.hex_1e.hex_09.Thm_AnalyticReference_An_exists_emb_fam
-- name    : AnalyticReference.An.exists_emb_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:13:13.894016+00:00
-- url     : https://prove2.me/theorems/1e096974-5a65-5ac1-a2a7-23f033e443fa
-- title:
--   An: exists emb fam
-- statement:
--   The An construction uses the exists emb fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtEval.lean#L291-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtEval.lean#L291-L324

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem AnalyticReference.An.exists_emb_fam (𝔐 : HodgeCpt Y S y) {n : ℕ} {gm : (Fin n → ℂ) → (Σ k, J k) → ℂ}
    (hq : ∀ q, AnalyticAt ℂ (fun t => gm t q) 0) {z₀ : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} (hz : CoordsAt 𝔐.ξ y z₀ (gm 0)) :
    ∃ s : c.F →+* ℂ, ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ∀ z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X, CoordsAt 𝔐.ξ y z (gm t) →
      ∀ a, ValAt 𝔐.ξ z (𝔐.cst a) (s a) := by sorry
