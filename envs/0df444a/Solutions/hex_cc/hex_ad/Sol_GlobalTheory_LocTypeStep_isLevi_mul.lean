-- Prove2me | solution 1 for GlobalTheory.LocTypeStep.isLevi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:49:41.196487+00:00
-- url     : https://prove2.me/submissions/da103535-66f1-4806-88f9-4f80ccc5d026

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_5c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianPlaneUnipotentIdentityStatement
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegralStatement
import Definitions.hex_2a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestrictionStatement
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProductStatement
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExistsStatement
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidue
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
noncomputable section
open GlobalTheory GlobalTheory.LocTypeStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.LocTypeStep
theorem _root_.solution {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {t s : (AE F E)ˣ}
    {γ h₁ : UA σ W₁.J} {m m' : UA σ W.J} (h : IsLevi (W₁ := W₁) H t γ m) (h' : IsLevi (W₁ := W₁) H s h₁ m') :
    IsLevi (W₁ := W₁) H (t * s) (γ * h₁) (m * m') := by
  have e : mat (m * m') = mat m * mat m' := rfl
  have e1 : mat (γ * h₁) = mat γ * mat h₁ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, ← Matrix.mulVec_mulVec, h'.1, Matrix.mulVec_smul, h.1, smul_smul, Units.val_mul, mul_comm]
  · rw [e, ← Matrix.mulVec_mulVec, h'.2.1, Matrix.mulVec_smul, h.2.1, smul_smul, mul_inv_rev, Units.val_mul, map_mul]
  · rw [e, Matrix.mul_assoc, h'.2.2, e1, ← Matrix.mul_assoc, h.2.2, Matrix.mul_assoc]
end GlobalTheory.LocTypeStep
