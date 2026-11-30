-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.nmHasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:28.731545+00:00
-- url     : https://prove2.me/submissions/c4a063a0-c5f0-4de6-ae26-503c2f287c9c

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
import Definitions.hex_21.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_HasseEt
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmHasse
import Theorems.hex_1e.hex_95.Thm_UpperTheory_ConvolutionTheory_D_galField
import Theorems.hex_82.hex_0b.Thm_UpperTheory_ConvolutionTheory_D_hasseEt
import Theorems.hex_14.hex_09.Thm_UpperTheory_ConvolutionTheory_D_nmAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
private theorem root_isUnit {F : Type} [Field F] (p : F[X]) (h : p.coeff 0 ≠ 0) :
    IsUnit (AdjoinRoot.root p) := by
  have h1 : AdjoinRoot.mk p (X * p.divX + C (p.coeff 0)) = 0 := by
    rw [X_mul_divX_add, AdjoinRoot.mk_self]
  rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_eq_zero_iff_eq_neg] at h1
  exact isUnit_of_mul_isUnit_left (h1 ▸ ((Ne.isUnit h).map (AdjoinRoot.of p)).neg)
private theorem root_reduced {F : Type} [Field F] (p : F[X]) (h : p.Separable) :
    IsReduced (AdjoinRoot p) :=
  (Ideal.isRadical_iff_quotient_reduced _).1
    (isRadical_iff_span_singleton.1 h.squarefree.isRadical)
end

set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.D.NmHasse := by
  intro F E _ _ _ _ _ _ σ hσ n γ hγ hf hi
  have hG := galField F E σ hσ
  haveI : IsCyclic (E ≃ₐ[F] E) := ⟨⟨σ, hσ⟩⟩
  haveI := root_reduced _ hγ
  haveI : Module.Finite F (AdjoinRoot (cp γ)) := (Matrix.charpoly_monic _).finite_adjoinRoot
  have hu : IsUnit (AdjoinRoot.root (cp γ)) := by
    refine root_isUnit _ fun h0 => ?_
    have h1 := Matrix.det_eq_sign_charpoly_coeff γ.val
    rw [cp] at h0
    rw [h0, mul_zero] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero h1
  refine (nmAlg F E F σ _ hG n γ hγ).2.2 (hasseEt F E _ hu.unit (fun v => ?_) fun v => ?_)
  · exact (nmAlg F E _ σ _ hG n γ hγ).1.1 (hf v)
  · exact (nmAlg F E _ σ _ hG n γ hγ).1.1 (hi v)
end UpperTheory.ConvolutionTheory.D
