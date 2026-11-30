-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.glue_mem_mcPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:50:36.34521+00:00
-- url     : https://prove2.me/submissions/f6f39a0f-6d64-45cf-b98b-85003c948d6a

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Theorems.hex_14.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Tw_eval_inc
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Tw_eval_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution {p : ℕ} {Q : Ideal (MRing ι)} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts Q)
    {v : Fin 2 → ℂ} (hv : v 0 ^ 2 + (p : ℂ) * v 1 ^ 2 = 0) (hv1 : v 1 ≠ 0) :
    glue z v ∈ mcPts (twist p Q) := by
  refine ⟨fun o => ?_, fun f hf => ?_⟩
  · cases o with
    | none => exact ⟨(1 : Fin 2), hv1⟩
    | some k => exact hz.1 k
  · have hle : twist p Q ≤ RingHom.ker ((eval (glue z v)).comp (map (Int.castRingHom ℂ))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun g hg => ?_) ?_
      · show eval (glue z v) (map (Int.castRingHom ℂ) (inc g)) = 0
        rw [eval_inc]; exact hz.2 g hg
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show eval (glue z v) (map (Int.castRingHom ℂ) (quad p)) = 0
        rw [eval_quad]; exact hv
    exact hle hf
end GlobalTheory.CompanionTheory.Ar.Tw
