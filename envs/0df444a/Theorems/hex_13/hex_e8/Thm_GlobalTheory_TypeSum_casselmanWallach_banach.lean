-- Prove2me | Theorems.hex_13.hex_e8.Thm_GlobalTheory_TypeSum_casselmanWallach_banach
-- name    : GlobalTheory.TypeSum.casselmanWallach_banach
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:09:15.81569+00:00
-- url     : https://prove2.me/theorems/13e8a6d3-f282-5669-9c57-fb419252b59f
-- title:
--   Type Sum: casselman Wallach banach
-- statement:
--   The Type Sum construction uses the casselman Wallach banach property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CasselmanWallachExtensionBanachTarget.lean#L151-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CasselmanWallachExtensionBanachTarget.lean#L151-L225

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermitianJmBracket
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_a0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRepStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CasselmanWallachExtensionBanachTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum

theorem GlobalTheory.TypeSum.casselmanWallach_banach : GlobalTheory.Published.CasselmanWallach → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx n → (H →L[ℂ] H)), Std ε σ → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (ρ : Mx n → (E →L[ℂ] E)), ModRep ε ρ → ∀ T₀ : H →ₗ[ℂ] E, (∀ k ∈ Kset ε, ∀ v, IsKFin ε σ v → T₀ (σ k v) = ρ k (T₀ v)) → (∀ X ∈ lieSet ε, ∀ v, IsKFin ε σ v → HasDerivAt (fun t : ℝ => ρ (NormedSpace.exp (t • X)) (T₀ v)) (T₀ (dRep σ X v)) 0) → ∃ T : H →ₗ[ℂ] E, (∀ v, IsKFin ε σ v → T v = T₀ v) ∧ (∀ g ∈ UJset ε, ∀ w, Sm ε σ w → T (σ g w) = ρ g (T w)) ∧ ∃ (S : List (List (Mx n))) (C : ℝ), Words (lieSet ε) S ∧ ∀ w, Sm ε σ w → ‖T w‖ ≤ C * sobNorm σ S w := by sorry
