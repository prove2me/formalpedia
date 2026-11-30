-- Prove2me | solution 1 for GroundTheory.Automorphic.ratForm_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:21.747073+00:00
-- url     : https://prove2.me/submissions/f3a29116-3ecb-4e32-9815-ecb85203dc9c

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Theorems.hex_06.hex_18.Thm_GroundTheory_Automorphic_realEmb_mul_hermTrace_pos
import Theorems.hex_1e.hex_d3.Thm_GroundTheory_Automorphic_trace_eq_sum_realEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
namespace GroundTheory.Automorphic
theorem _root_.solution (hreal : ∀ w : InfinitePlace K, w.IsReal) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {x : ι → K ⊗[K] E} (hx : x ≠ 0) : 0 < ratForm H θ x x := by
  have : (0 : ℝ) < (ratForm H θ x x : ℝ) := by
    rw [ratForm, trace_eq_sum_realEmb hreal]
    exact Finset.sum_pos (fun w _ => realEmb_mul_hermTrace_pos hθ (hreal w) hx) Finset.univ_nonempty
  exact_mod_cast this
end GroundTheory.Automorphic
