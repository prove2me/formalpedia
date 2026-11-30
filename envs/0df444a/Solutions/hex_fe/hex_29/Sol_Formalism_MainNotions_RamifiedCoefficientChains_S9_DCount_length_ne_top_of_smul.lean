-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.length_ne_top_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:40:34.514983+00:00
-- url     : https://prove2.me/submissions/d471e948-1a38-4930-baaa-bfff4efc0f75

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
theorem _root_.solution {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (x : O) (hx : x ≠ 0) (h : ∀ m : M, x • m = 0) : Module.length O M ≠ ⊤ := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O M
  have hI : ∀ i : Fin n, Ideal.span {x} ≤
      LinearMap.ker (LinearMap.toSpanSingleton O M (f (Pi.single i 1))) := by
    intro i
    rw [Ideal.span_le]
    rintro _ rfl
    simp [h]
  let g : (Fin n → O ⧸ Ideal.span {x}) →ₗ[O] M :=
    ∑ i, ((Ideal.span {x}).liftQ _ (hI i)) ∘ₗ LinearMap.proj i
  have hg : Function.Surjective g := by
    intro m
    obtain ⟨v, rfl⟩ := hf m
    refine ⟨fun i => Submodule.Quotient.mk (v i), ?_⟩
    have hv : v = ∑ i, v i • Pi.single i (1 : O) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul]; rfl
  have h1 : Module.length O (O ⧸ Ideal.span {x}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_span_singleton O (mem_nonZeroDivisors_of_ne_zero hx))
  have h2 := Module.length_le_of_surjective g hg
  rw [Module.length_pi] at h2
  intro htop
  rw [htop, top_le_iff] at h2
  rcases WithTop.mul_eq_top_iff.mp h2 with h3 | h3
  · exact h1 h3.2
  · have := ENat.card_eq_top.mp h3.1
    exact not_finite (Fin n)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
