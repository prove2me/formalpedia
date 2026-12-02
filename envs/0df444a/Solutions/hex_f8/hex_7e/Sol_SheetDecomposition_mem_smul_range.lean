-- Prove2me | solution 1 for SheetDecomposition.mem_smul_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:15.576002+00:00
-- url     : https://prove2.me/submissions/64a8cd44-be4a-48fb-aab7-83d120a6ceac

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
omit [NumberField E]
namespace SheetDecomposition
theorem _root_.solution (hi : Function.Injective e) (I : Ideal (𝓞 E)) (x : Λ) :
    e x ∈ I • LinearMap.range e ↔ x ∈ I • (⊤ : Submodule (𝓞 E) Λ) := by
  rw [← Submodule.map_top, ← Submodule.map_smul'']
  exact ⟨fun ⟨y, hy, h⟩ => hi h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
end SheetDecomposition
