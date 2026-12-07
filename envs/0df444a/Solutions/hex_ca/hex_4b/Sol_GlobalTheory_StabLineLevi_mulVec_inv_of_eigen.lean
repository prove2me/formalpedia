-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.mulVec_inv_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:01:00.576045+00:00
-- url     : https://prove2.me/submissions/22b333e5-72ee-436c-8e69-deb2caecfa42

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_b3.hex_ea.Thm_P2M_GlobalTheory_StabLineLevi_mat_inv_mul__528731b9cdc9
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.StabLineLevi
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) (v : Fin n → AE F E) (s : (AE F E)ˣ)
    (h : mat a *ᵥ v = s.1 • v) : mat a⁻¹ *ᵥ v = (s⁻¹).1 • v := by
  have h1 : s.1 • (mat a⁻¹ *ᵥ v) = v := by
    rw [← mulVec_smul, ← h, mulVec_mulVec, mat_inv_mul', one_mulVec]
  calc mat a⁻¹ *ᵥ v = ((s⁻¹).1 * s.1) • (mat a⁻¹ *ᵥ v) := by rw [Units.inv_mul, one_smul]
    _ = (s⁻¹).1 • v := by rw [mul_smul, h1]
end GlobalTheory.StabLineLevi
