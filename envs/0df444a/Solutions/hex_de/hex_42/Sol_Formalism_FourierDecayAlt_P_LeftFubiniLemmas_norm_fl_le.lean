-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.norm_fl_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:23.790867+00:00
-- url     : https://prove2.me/submissions/de1af51e-0e56-4b98-831a-ed1a9d3b19ee

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Theorems.hex_c3.hex_60.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_pi_comp
import Theorems.hex_f8.hex_7e.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_psiStar
import Theorems.hex_91.hex_0c.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_xiP
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_87.hex_1d.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi__le_f3e5741f45f1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
theorem solution (Bj : B.RealPlaceData k ρ Wp Wq) (z0 z0' : Fin (2 * (p + ρ) + k + 1) → ℂ) (σ : Equiv.Perm (Fin p))
    (d : Fin p → ℂ) (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (g : B.Mat k ρ) (q : B.SS k ρ × U.Xi k p 0 ρ σ)
    (hq : Bj.inSS q.1) :
    ‖FL Bj z0 z0' σ d H g q‖ ≤ ‖H (U.gaXi k ρ σ d q.2 (fun a => a.elim0) (B.sgs q.1 g))‖ := by
  unfold FL
  rw [norm_smul, norm_xiP, one_mul, norm_pi_comp Bj hq.1]
  have hi : (Matrix.of q.1.2.1 : B.Mat k ρ)⁻¹ ∈ UWset k ρ Bj.z' :=
    (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k ρ Bj.z').inv_mem _ hq.2.2.1
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, norm_psiStar, one_mul]
  simpa using mul_le_mul_of_nonneg_left (opNorm_pi'_le Bj hi) (norm_nonneg (H _))
