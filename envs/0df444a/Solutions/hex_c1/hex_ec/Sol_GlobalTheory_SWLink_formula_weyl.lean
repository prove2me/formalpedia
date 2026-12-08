-- Prove2me | solution 1 for GlobalTheory.SWLink.formula_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:58:21.167784+00:00
-- url     : https://prove2.me/submissions/51e9868e-04a9-40d4-8303-be20a60cc86e

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjointStatement
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPtAnti
import Theorems.hex_f7.hex_c2.Thm_GlobalTheory_SWLink_IsTrans_right
import Theorems.hex_67.hex_89.Thm_GlobalTheory_SWLink_mat_inv_weyl
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_SWLink_zmul
import Theorems.hex_db.hex_11.Thm_GlobalTheory_SWLink_mulo
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_RatEqui_adj_one
import Theorems.hex_f4.hex_15.Thm_GlobalTheory_SWLink_IsChartW_pt_mul
import Theorems.hex_6a.hex_7d.Thm_GlobalTheory_SWLink_trA_inner_comm
import Theorems.hex_71.hex_15.Thm_GlobalTheory_SchwartzCoord_mem_schwartzA_comp_coord
import Theorems.hex_2b.hex_9c.Thm_GlobalTheory_SplitOnto_adj_one
import Theorems.hex_16.hex_c3.Thm_GlobalTheory_UnitarySplit_adj_one
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one



set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLink
variable {D : D7} {n : ℕ} {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D V.rank n)} {ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ V.rank n)}
  {J : Matrix (Fin n) (Fin n) D.host.E} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E}
  {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* StdUnn.G D n} {ι : UD D (-V.gram) ≃ₜ* GA D V} {d : ℕ}
  {ε : Module.Basis (Fin d) D.host.F D.host.E} {co : Dbx V J₂ d}
  {om : UD D (-V.gram) × UD D J₂ →* Module.End ℂ ((Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ)}
namespace GlobalTheory.SWLink
theorem _root_.solution (hθ : IsInfFam θ) (hω : StdUnn.IsWeilSch ψ χ θ V μ ω) (hκ : IsChartW T κ) (hco : IsCoord V T ε co)
    [MeasurableSpace (Fin V.rank × Fin n × Fin d → AF D.host.F)] {μ' : Measure (Fin V.rank × Fin n × Fin d → AF D.host.F)}
    (hμ : ∀ f : (Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ, ∫ y, f y ∂μ' = ∫ x, f (coord ε x) ∂μ)
    (hom : IsTrans ε ι κ ω om) {w : UD D J₂} (hw : StdUnn.mat (κ w) = StdUnn.blk4 0 1 (-1) 0)
    {φ : (Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ}
    (hφ : φ ∈ schA D.host.F (Fin V.rank × Fin n × Fin d)) (x : Mx D V.rank n) :
    om (1, w) φ (co.e (pt T 0 x)).1 = 1 * ∫ y, φ y * ψ (y ⬝ᵥ (co.e (pt T 0 x ⬝ (umat w⁻¹)ᵀ)).2) ∂μ' := by
  have hS := GlobalTheory.SchwartzCoord.mem_schwartzA_comp_coord D θ hθ V.rank n d ε ⟨φ, hφ⟩
  have h2 : StdUnn.mat (κ w⁻¹) = StdUnn.blk4 0 (-1) 1 0 := by rw [map_inv]; exact mat_inv_weyl hw
  have e0 : ((0 : Mx D V.rank n) ⬝ adj (0 : Mx D n n) + x ⬝ adj (-1 : Mx D n n) : Mx D V.rank n) = -x := by
    rw [zmul, zero_add, adj_neg, adj_one, Matrix.mul_neg, mulo]
  rw [hκ.pt_mul h2, e0, (hco _ _).1, hom.right _ hφ ⟨_, hS⟩ rfl, hω.weyl _ hw, one_mul, hμ]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e1 : StdUnn.inner V y (-x) = -StdUnn.inner V y x := by
    rw [StdUnn.inner, StdUnn.inner, Matrix.mul_neg, Matrix.mul_neg]
  have e3 : ∀ z : AE D, StdUnn.trA (-z) = -StdUnn.trA z := fun z => map_neg _ z
  beta_reduce
  rw [(hco _ _).2, e1, Matrix.trace_neg, e3, neg_neg, trA_inner_comm]
  rfl
end GlobalTheory.SWLink
