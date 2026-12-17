-- Prove2me | solution 1 for GlobalTheory.CurvInterp.Block.opNorm_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:30.119069+00:00
-- url     : https://prove2.me/submissions/08a5287c-91b1-4ab0-aa73-2fe88a95f735

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydiscStatement
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionMatrixGramOperatorNormLe
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_66.hex_92.Thm_GlobalTheory_HermFrame_form_mulVec
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.Block
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory.CurvInterp.Block
theorem _root_.solution {K A : Matrix n n ℂ} (hK : K.PosDef) (hA : IsUnit A.det) (F : Matrix n n ℂ) :
    opNorm (Aᵀ * K * Aᴴᵀ) (Aᵀ * K * Aᴴᵀ) (A⁻¹ * F * A) ≤ opNorm K K F := by
  have h : ∀ v, gnorm (Aᵀ * K * Aᴴᵀ) v = gnorm K (A *ᵥ v) := fun v => by
    rw [gnorm, gnorm, form_mulVec, form]
  refine opNorm_le_of_bound (opNorm_nonneg _ _ _) fun v => ?_
  rw [h, h, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hA, ← mulVec_mulVec]
  exact gnorm_mulVec_le hK hK.posSemidef F _
end GlobalTheory.CurvInterp.Block
