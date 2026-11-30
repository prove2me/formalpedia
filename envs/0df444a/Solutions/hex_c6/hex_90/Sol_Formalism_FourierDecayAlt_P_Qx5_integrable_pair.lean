-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.integrable_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:25.323896+00:00
-- url     : https://prove2.me/submissions/d454d18f-5f21-4078-a9ea-d7b6ba2070d8

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_d1.hex_c2.Thm_Formalism_FourierDecayAlt_P_Qx5_smooth_clm
import Theorems.hex_e4.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_smoothLev_continuousOn
import Theorems.hex_d5.hex_af.Thm_Formalism_FourierDecayAlt_P_Qx5_integrable_cpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ)
    (Φ Ψ : RadSp k r z z' π π') {c : Fin r → ℂ} (hc : c ∈ OmX r) {K : Set (Mx k r)} (hK : IsCompact K)
    (hKD : K ⊆ Dp k r z z') (h0 : ∀ g ∈ Glev k r (Fin.last r), g ∉ K → (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = 0)
    (φ : (Wq →L[ℂ] Wp) →L[ℂ] ℂ) :
    Integrable (fun x : Mt k r => φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) *
      star (φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)))) μ ∧
    Integrable (fun x : Mt k r => φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) *
      star (φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)))) μ := by
  have c1 := smoothLev_continuousOn (smooth_clm φ (slice_smooth Φ.2 hc))
  have c2 := smoothLev_continuousOn (smooth_clm φ (slice_smooth Ψ.2 hc))
  constructor
  · refine integrable_cpt hμ (p := fun x => φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c x) *
      star (φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c x))) hK hKD (c2.mul (continuous_star.comp_continuousOn c1)) ?_
    intro g hg hgK
    simp [h0 g hg hgK]
  · refine integrable_cpt hμ (p := fun x => φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c x) *
      star (φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c x))) hK hKD (c1.mul (continuous_star.comp_continuousOn c2)) ?_
    intro g hg hgK
    simp [h0 g hg hgK]
end Formalism.FourierDecayAlt.P.Qx5
