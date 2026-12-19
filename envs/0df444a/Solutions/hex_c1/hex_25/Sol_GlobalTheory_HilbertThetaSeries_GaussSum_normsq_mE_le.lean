-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.GaussSum.normsq_mE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:16:54.756523+00:00
-- url     : https://prove2.me/submissions/e558e3f5-4ab9-493a-aa98-7163a45c9c9a

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_a7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GaussSumBound
import Theorems.hex_7c.hex_02.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_reAt_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_TPos_reAt_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussSum
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
open scoped Classical
namespace GlobalTheory.HilbertThetaSeries.GaussSum
theorem _root_.solution (x : F) : ‖mixedEmbedding F x‖ ^ 2 ≤ ∑ v, reAt v x ^ 2 := by
  have hS : 0 ≤ ∑ v, reAt v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : ‖mixedEmbedding F x‖ ≤ Real.sqrt (∑ v, reAt v x ^ 2) := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun w => ?_
      rw [mixedEmbedding.mixedEmbedding_apply_isReal, Real.norm_eq_abs]
      have : InfinitePlace.embedding_of_isReal w.2 x = reAt w.1 x := by rw [reAt_eq]
      rw [this]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun v => reAt v x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w.1))
    · haveI : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
        ⟨fun w => (InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩
      rw [Subsingleton.elim (mixedEmbedding F x).2 0, norm_zero]
      exact Real.sqrt_nonneg _
  calc ‖mixedEmbedding F x‖ ^ 2 ≤ Real.sqrt (∑ v, reAt v x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
    _ = ∑ v, reAt v x ^ 2 := Real.sq_sqrt hS
end GlobalTheory.HilbertThetaSeries.GaussSum
