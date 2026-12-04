-- Prove2me | solution 1 for GlobalTheory.TiltFaithful.near_of_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:19:47.413518+00:00
-- url     : https://prove2.me/submissions/b3109c24-0a71-4fef-970c-887baab4add4

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
import Theorems.hex_1e.hex_e1.Thm_GlobalTheory_Cyc_TraceTilt_mk_eq_zero_iff
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltFaithful
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (T : Finset (GQ l)) (d : GQ l) (x : OCb l)
    (y : OC l) (hy : PreTilt.coeff 0 x = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y)
    (b : Om l) (r : ℝ) (hr : (l : ℝ)⁻¹ ≤ r) (hb : ‖(b : PadicComplex l) - y‖ ≤ r)
    (hd : AI.actT d (∑ t ∈ T, AI.actT t x) = ∑ t ∈ T, AI.actT t x) :
    ‖d (∑ t ∈ T, t b) - ∑ t ∈ T, t b‖ ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hb
  choose z hz hz' using fun s => AI.actT_coeff s x 0 y hy
  have hd' : ∑ t ∈ T, AI.actT (d * t) x = ∑ t ∈ T, AI.actT t x := by
    rw [← hd, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul AI.actT, RingAut.mul_apply]
  have h1 := congrArg (PreTilt.coeff 0) hd'
  rw [map_sum, map_sum, Finset.sum_congr rfl fun s _ => hz' (d * s),
    Finset.sum_congr rfl fun s _ => hz' s] at h1
  have h2 : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)})
      (∑ s ∈ T, (z (d * s) - z s)) = 0 := by
    rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
    exact sub_eq_zero.2 h1
  rw [mk_eq_zero_iff] at h2
  have h3 : ((∑ s ∈ T, (z (d * s) - z s) : OC l) : PadicComplex l) =
      ∑ s ∈ T, (AI.actC (d * s) y - AI.actC s y) := by
    rw [show ((∑ s ∈ T, (z (d * s) - z s) : OC l) : PadicComplex l) =
      ∑ s ∈ T, ((z (d * s) - z s : OC l) : PadicComplex l) from
      map_sum (PadicComplexInt l).subtype _ _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz, ← hz]
    rfl
  have h5 : ((d (∑ t ∈ T, t b) - ∑ t ∈ T, t b : Om l) : PadicComplex l) =
      ∑ s ∈ T, (AI.actC (d * s) ((b : PadicComplex l) - y) - AI.actC s ((b : PadicComplex l) - y)) +
        ∑ s ∈ T, (AI.actC (d * s) y - AI.actC s y) := by
    rw [← Finset.sum_add_distrib, map_sum, ← Finset.sum_sub_distrib, PadicComplex.coe_eq, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sub, map_sub, map_sub, AI.actC_ext, AI.actC_ext, PadicComplex.coe_eq,
      PadicComplex.coe_eq, AlgEquiv.mul_apply]
    ring
  rw [← PadicComplex.norm_extends l, h5]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((h3 ▸ h2).trans hr))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun s _ => ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [AI.actC_norm]; exact hb
  · rw [norm_neg, AI.actC_norm]; exact hb
end GlobalTheory.TiltFaithful
