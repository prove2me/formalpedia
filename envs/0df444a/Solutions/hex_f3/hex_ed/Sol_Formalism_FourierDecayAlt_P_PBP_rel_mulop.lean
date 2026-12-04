-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.rel_mulop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:51.710881+00:00
-- url     : https://prove2.me/submissions/7cb69e38-61a7-42ca-a0ca-9553adda9c8f

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_05.hex_26.Thm_Formalism_FourierDecayAlt_P_PBP_rd_op_mul
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_44.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_rel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {π : Mx k n → (Wp →L[ℂ] Wp)} {π' : Mx k n → (Wq →L[ℂ] Wq)}
variable (hn : 1 + ρ = n) {z z' : Fin (2 * n + k + 1) → ℂ} (y : (Fin ρ → ℂ) × Mx k ρ) (hc : y.1 ∈ OmX ρ)
  (hdom : ∀ τ : ℂ, τ ≠ 0 → (pt0 hn y.1 τ, D.castM hn (ιLev k 1 ρ y.2)) ∈ DomR k n z z')
  (X : ActualOps k n z z' π π')
include hc
namespace Formalism.FourierDecayAlt.P.PBP
theorem _root_.solution (i i' : Fin 6) (m m' : ℂ → ℂ) (hm : ContDiffOn ℝ ∞ m {τ | τ ≠ 0})
    (hm' : ContDiffOn ℝ ∞ m' {τ | τ ≠ 0})
    (h1 : ∀ (Φ : RadSp k n z z' π π') τ, τ ≠ 0 → opL (⟨0, by omega⟩ : Fin n) i
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) =
        m τ • (Φ : Fn k n (Wq →L[ℂ] Wp)) (pt0 hn y.1 τ) (D.castM hn (ιLev k 1 ρ y.2)))
    (h2 : ∀ (Φ : RadSp k n z z' π π') τ, τ ≠ 0 → opL (⟨0, by omega⟩ : Fin n) i'
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) =
        m' τ • (Φ : Fn k n (Wq →L[ℂ] Wp)) (pt0 hn y.1 τ) (D.castM hn (ιLev k 1 ρ y.2))) :
    Rel (rdL hn y hdom) (mkP (X.op ⟨0, by omega⟩ i) (X.op ⟨0, by omega⟩ i'))
      (mkP (opM (E := Wq →L[ℂ] Wp) m hm) (opM m' hm')) := by
  refine rel_mk (fun Φ => ?_) (fun Φ => ?_)
  · exact Subtype.ext (funext fun τ => (rd_op_mul hn y hc hdom X Φ i m (h1 Φ) τ).symm)
  · exact Subtype.ext (funext fun τ => (rd_op_mul hn y hc hdom X Φ i' m' (h2 Φ) τ).symm)
end Formalism.FourierDecayAlt.P.PBP
