-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.rel_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:16.031487+00:00
-- url     : https://prove2.me/submissions/33800852-80ad-4a7c-8079-331e2056e024

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_28.hex_67.Thm_Formalism_FourierDecayAlt_P_PBP_rd_op_p
import Theorems.hex_07.hex_00.Thm_Formalism_FourierDecayAlt_P_PBP_rd_op_pb
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_44.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_rel_mk
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg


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
theorem _root_.solution : Rel (rdL hn y hdom) (mkP (X.op ⟨0, by omega⟩ 0) (-X.op ⟨0, by omega⟩ 3))
    (site1 (E := Wq →L[ℂ] Wp) (kapM n k)).p := by
  refine rel_mk (fun Φ => ?_) (fun Φ => ?_)
  · exact Subtype.ext (funext fun τ => (rd_op_p hn y hc hdom X Φ τ).symm)
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (Subtype.ext (funext fun τ => (rd_op_pb hn y hc hdom X Φ τ).symm))
end Formalism.FourierDecayAlt.P.PBP
