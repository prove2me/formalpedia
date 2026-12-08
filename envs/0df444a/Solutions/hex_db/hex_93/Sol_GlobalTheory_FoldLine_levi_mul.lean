-- Prove2me | solution 1 for GlobalTheory.FoldLine.levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:21.097087+00:00
-- url     : https://prove2.me/submissions/9a8eab6b-5281-4be5-818e-3de1d559fe8a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzero
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviHaarStabilizerMeasureStatement
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegralStatement
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPointsStatement
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBisStatement
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRationalPointVectorActionStatement
import Definitions.hex_b5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviDecompositionStatement
import Definitions.hex_9f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainAltBis
import Definitions.hex_73.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainParabolicIntegral
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FoldLine
namespace GlobalTheory.FoldLine
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} (H : Plane E d d₁) {t t' : (AE F E)ˣ} {h₁ h₁' : UA σ W₁.J}
    {h h' : UA σ W.J} (e : IsLevi H t h₁ h) (e' : IsLevi H t' h₁' h') : IsLevi H (t * t') (h₁ * h₁') (h * h') := by
  obtain ⟨ex, ey, eι⟩ := e
  obtain ⟨ex', ey', eι'⟩ := e'
  have mm : ∀ {k : ℕ} {J : Matrix (Fin k) (Fin k) E} (a b : UA σ J), mat (a * b) = mat a * mat b := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [mm, ← Matrix.mulVec_mulVec, ex', Matrix.mulVec_smul, ex, smul_smul, Units.val_mul, mul_comm]
  · rw [mm, ← Matrix.mulVec_mulVec, ey', Matrix.mulVec_smul, ey, smul_smul, mul_inv_rev, Units.val_mul, map_mul]
  · rw [mm, mm, Matrix.mul_assoc, eι', ← Matrix.mul_assoc, eι, Matrix.mul_assoc]
end GlobalTheory.FoldLine
