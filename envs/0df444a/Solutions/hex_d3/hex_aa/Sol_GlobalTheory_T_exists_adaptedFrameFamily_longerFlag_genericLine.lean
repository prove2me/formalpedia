-- Prove2me | solution 1 for GlobalTheory.T.exists_adaptedFrameFamily_longerFlag_genericLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:57.846486+00:00
-- url     : https://prove2.me/submissions/368e7cbf-1541-4ece-a546-818a53a69252

import Mathlib
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedFrameFamilyLongerFlagGenericLine
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_cd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedFrameFamilyLongerFlagGenericLineStatement
import Theorems.hex_19.hex_80.Thm_GlobalTheory_FlagBundle_exists_fr_stepSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω Ω' : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (ι : Type) [Finite ι] (m k k' : ι → ℕ) (S : Fr M m k) (τ : ι) (hk : k τ < m τ) (A₀ : Mat m Ω) (EE : M.Lat (Rest m k τ)) (s : Rest m k τ → Ω'), k' τ = k τ + 1 → (∀ τ', τ' ≠ τ → k' τ' = k τ') → A₀ ∈ S.S (genericPoint M.Z) → (∀ z, ∀ A ∈ S.S z, (dualBlock k τ A₀ A).det ≠ 0 ∧ EE.E z = Submodule.span (M.O z) (Set.range (dualBlock k τ A₀ A))) → ProjPoints M EE M' φ f s → ∃ S' : Fr M' m k', ∀ z', S'.S z' = stepSet S τ hk A₀ M' φ f s z' := by
  first | exact @GlobalTheory.FlagBundle.exists_fr_stepSet | exact GlobalTheory.FlagBundle.exists_fr_stepSet | (intros; apply GlobalTheory.FlagBundle.exists_fr_stepSet <;> assumption)
end _root_.GlobalTheory.T
