-- Prove2me | solution 1 for GlobalTheory.CircleDop.hasDerivAt_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:57.381304+00:00
-- url     : https://prove2.me/submissions/d50ccb0a-7a8e-4432-ab88-4f34be119b69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicDerivative
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_72.hex_00.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_hasDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CircleDop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.CircleDop
theorem _root_.solution {f : GAd σ J → ℂ} (hf : GlobalTheory.WeakHolFamily.SmoothLines σ J f) {γ : ℝ → GAd σ J}
    (hγ : IsRealLine σ J γ) (hadd : ∀ s t, γ (s + t) = γ s * γ t) (g : GAd σ J) (t : ℝ) :
    HasDerivAt (fun u => f (g * γ u)) (lineDer γ f (g * γ t)) t := by
  have h0 : HasDerivAt (fun u => f (g * γ t * γ u)) (lineDer γ f (g * γ t)) (t - t) := by
    rw [sub_self]; exact (GlobalTheory.WeakHolFamily.differentiable_line hf hγ (g * γ t) 0).hasDerivAt
  have h1 := HasDerivAt.comp_sub_const t t h0
  have e : (fun u => f (g * γ u)) = fun x => f (g * γ t * γ (x - t)) := funext fun u => by
    rw [mul_assoc, ← hadd, add_sub_cancel]
  rw [e]
  exact h1
end GlobalTheory.CircleDop
