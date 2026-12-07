-- Prove2me | solution 1 for GlobalTheory.EisBig.stabL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:06:59.437127+00:00
-- url     : https://prove2.me/submissions/9ece6bd4-60b7-4e0a-8447-f715ddfc7ffb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_1b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumnsStatement
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizerStatement
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecompositionStatement
import Definitions.hex_f9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerTrivialStatement
import Definitions.hex_76.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerDoubleCosetStatement
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermFormula
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisBig
open GlobalTheory.EisCT
namespace GlobalTheory.EisBig
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x : Matrix (Fin n) (Fin 1) E) {p : GAd σ J}
    (hp : StabL σ J x p) : StabL σ J x p⁻¹ := by
  obtain ⟨l, hl⟩ := hp
  refine ⟨l⁻¹, ?_⟩
  have h1 : (matHom _ σ J p⁻¹).1 * (matHom _ σ J p).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  calc (matHom _ σ J p⁻¹).1 * adMat F x
      = (l⁻¹ : (AF F ⊗[F] E)ˣ).1 • ((matHom _ σ J p⁻¹).1 * (l.1 • adMat F x)) := by
        rw [Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
    _ = (l⁻¹ : (AF F ⊗[F] E)ˣ).1 • adMat F x := by
        rw [← hl, ← Matrix.mul_assoc, h1, Matrix.one_mul]
end GlobalTheory.EisBig
