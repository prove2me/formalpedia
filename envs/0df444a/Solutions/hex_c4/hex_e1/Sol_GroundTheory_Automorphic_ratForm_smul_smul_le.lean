-- Prove2me | solution 1 for GroundTheory.Automorphic.ratForm_smul_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:02.754371+00:00
-- url     : https://prove2.me/submissions/d7235dbe-6133-4fc3-8d82-e2a925549160

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_64.hex_f9.Thm_GroundTheory_Automorphic_hermTrace_smul_smul_of
import Theorems.hex_ba.hex_7d.Thm_GroundTheory_Automorphic_realEmb_mul_hermTrace_nonneg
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
namespace GroundTheory.Automorphic
theorem _root_.solution (hreal : ∀ w : InfinitePlace K, w.IsReal) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {z : K ⊗[K] E} {n : K} (hz : conjBase K E K z * z = algebraMap K (K ⊗[K] E) n)
    (x : ι → K ⊗[K] E) :
    (ratForm H θ (z • x) (z • x) : ℝ) ≤ (∑ w, |realEmb hreal w n|) * ratForm H θ x x := by
  rw [ratForm, ratForm, hermTrace_smul_smul_of hz, trace_eq_sum_realEmb hreal,
    trace_eq_sum_realEmb hreal, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have h0 : 0 ≤ realEmb hreal w (θ * hermTrace K H K x x) :=
    realEmb_mul_hermTrace_nonneg (b := b) hθ (hreal w) x
  rw [show θ * (n * hermTrace K H K x x) = n * (θ * hermTrace K H K x x) by ring, map_mul]
  have h1 : realEmb hreal w n ≤ ∑ w', |realEmb hreal w' n| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun w' => |realEmb hreal w' n|)
      (fun w' _ => abs_nonneg _) (Finset.mem_univ w))
  nlinarith
end GroundTheory.Automorphic
