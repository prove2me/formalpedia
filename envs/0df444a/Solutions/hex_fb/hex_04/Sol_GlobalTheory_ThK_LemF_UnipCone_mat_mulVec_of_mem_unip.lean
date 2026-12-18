-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.UnipCone.mat_mulVec_of_mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:12:37.992647+00:00
-- url     : https://prove2.me/submissions/144bc056-24e5-4ebc-8598-3623944c3587

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibleStatement
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_ea.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatibleStatement
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegral
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_ThK_TorusCentre_mat_mul
import Theorems.hex_6b.hex_df.Thm_GlobalTheory_ThK_TorusCentre_mat_one
import Theorems.hex_ea.hex_d0.Thm_GlobalTheory_UnipLine_mat_mul
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_UnipLine_mat_one
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.UnipCone
namespace GlobalTheory.ThK.LemF.UnipCone
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} (H' : Plane E d d₁) {g : UA σ W.J} (hg : g ∈ unip σ W H') :
    mat g *ᵥ incV F H'.x = incV F H'.x := by
  let S : Subgroup (UA σ W.J) :=
    { carrier := {g | mat g *ᵥ incV F H'.x = incV F H'.x}
      one_mem' := by
        show mat (1 : UA σ W.J) *ᵥ _ = _
        rw [GlobalTheory.StabHaar.mat_one, Matrix.one_mulVec]
      mul_mem' := by
        intro g h hg hh
        show mat (g * h) *ᵥ _ = _
        rw [GlobalTheory.StabHaar.mat_mul, ← Matrix.mulVec_mulVec, show mat h *ᵥ incV F H'.x = incV F H'.x from hh]
        exact hg
      inv_mem' := by
        intro g hg
        show mat g⁻¹ *ᵥ _ = _
        have hg' : mat g *ᵥ incV F H'.x = incV F H'.x := hg
        conv_lhs => rw [← hg']
        rw [Matrix.mulVec_mulVec, ← GlobalTheory.StabHaar.mat_mul, inv_mul_cancel, GlobalTheory.StabHaar.mat_one, Matrix.one_mulVec] }
  have hle : unip σ W H' ≤ S := (Subgroup.closure_le S).2 fun g hg => hg.1
  exact hle hg
end GlobalTheory.ThK.LemF.UnipCone
