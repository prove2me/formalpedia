-- Prove2me | solution 1 for GlobalTheory.SwapShearLines.inv_swap_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:25.596204+00:00
-- url     : https://prove2.me/submissions/b363bde4-ffb3-4937-b484-c9f2065879e4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Theorems.hex_f4.hex_55.Thm_P2M_GlobalTheory_SwapShearLines_mat_mul___7483f162b39c
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_SwapShearLines_inv_mulVec_of
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.SwapShearLines
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.SwapShearLines
theorem _root_.solution {d d₁ e : ℕ} {J : Matrix (Fin d) (Fin d) E} {H' : Plane E d d₁} {H₂ : Plane E d₁ e}
    {w : UA σ J} (hw : IsSwap H' H₂ w) {nn : AE F E → UA σ J} (hn : IsShear H' H₂ nn) (c : AE F E) :
    mat (w * nn c)⁻¹ *ᵥ incV F H'.x = incV F (H'.ι *ᵥ H₂.x) - c • incV F H'.x := by
  rw [mul_inv_rev, mat_mul'', ← Matrix.mulVec_mulVec, inv_mulVec_of w hw.2.2.2.1]
  apply inv_mulVec_of
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, (hn c).1, (hn c).2.1, add_sub_cancel_right]
end GlobalTheory.SwapShearLines
