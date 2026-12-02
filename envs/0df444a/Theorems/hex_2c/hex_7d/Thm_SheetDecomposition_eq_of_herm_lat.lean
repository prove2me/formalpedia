-- Prove2me | Theorems.hex_2c.hex_7d.Thm_SheetDecomposition_eq_of_herm_lat
-- name    : SheetDecomposition.eq_of_herm_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:23:20.584613+00:00
-- url     : https://prove2.me/theorems/2c7df2fc-9a12-5677-9a04-92d6e4c3588e
-- title:
--   Sheet Decomposition: eq of herm lat
-- statement:
--   The Sheet Decomposition construction uses the eq of herm lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolLevel.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolLevel.lean#L78-L94

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_e8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbedding
import Definitions.hex_41.hex_a0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {e : Λ →ₗ[𝓞 E] (Fin N → E)}
variable [IsCMField E]

theorem SheetDecomposition.eq_of_herm_lat (hL : IsLat (LinearMap.range e)) {G G' : Matrix (Fin N) (Fin N) E}
    (h : ∀ x y, herm G (e x) (e y) = herm G' (e x) (e y)) : G = G' := by sorry
