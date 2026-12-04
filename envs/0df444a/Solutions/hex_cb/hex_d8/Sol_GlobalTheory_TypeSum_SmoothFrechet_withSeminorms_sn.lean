-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.withSeminorms_sn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:27:45.003503+00:00
-- url     : https://prove2.me/submissions/70c79b8b-d380-460a-a964-614ff8bb5a89

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_TypeSum_SmoothFrechet_continuous_sn
import Theorems.hex_06.hex_48.Thm_GlobalTheory_TypeSum_SmoothFrechet_norm_le_sn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (hb : ∀ X : lie (Jm ε), ∑ j, φ j X • b j = X) : WithSeminorms (sn ρ b) := by
  have h1 : WithSeminorms fun l : List (lie (Jm ε)) => (normSeminorm ℂ E).comp (ev ρ l) := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, nhds_subtype, nhds_pi, Filter.pi, comap_iInf]
    refine iInf_congr fun l => ?_
    rw [comap_comap]
    show comap (fun v : Fam ε ρ => v.1 l) (𝓝 0) = comap (norm ∘ fun v : Fam ε ρ => v.1 l) (𝓝 0)
    rw [← comap_comap, comap_norm_nhds_zero]
  refine h1.congr (fun k => ?_) (fun l => ?_)
  · obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous h1 _ (continuous_sn (ρ := ρ) b k)
    exact ⟨s, C, h⟩
  · obtain ⟨C, hC, h⟩ := norm_le_sn (ρ := ρ) hb l
    refine ⟨{l.length}, ⟨C, hC⟩, fun v => ?_⟩
    rw [Finset.sup_singleton]
    exact h v
end GlobalTheory.TypeSum.SmoothFrechet
