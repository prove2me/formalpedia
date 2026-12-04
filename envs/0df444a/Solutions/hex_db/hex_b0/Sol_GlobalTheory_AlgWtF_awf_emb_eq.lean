-- Prove2me | solution 1 for GlobalTheory.AlgWtF.awf_emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:32:05.918345+00:00
-- url     : https://prove2.me/submissions/0d028dc3-d2b2-4df2-8197-68cb5daef106

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_da.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgWtF
open Formalism.L2.DIV
open scoped Matrix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {K : Type} [Field K]
namespace GlobalTheory.AlgWtF
theorem _root_.solution {κ : Type} [Fintype κ] (e : Module.Basis κ ℚ L) (σ : L →+* K) (x : L) :
    σ x = ∑ k : κ, σ (e k) * ((e.repr x k : ℚ) : K) := by
  conv_lhs => rw [← e.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, mul_comm]
end GlobalTheory.AlgWtF
