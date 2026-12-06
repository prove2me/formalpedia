-- Prove2me | solution 1 for GlobalTheory.ThK.FlagPar.conj_mem_unipCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:07.039748+00:00
-- url     : https://prove2.me/submissions/0bf15fd8-91cb-4324-b932-08e39d02a98e

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_ThK_FlagPar_act_inv
import Theorems.hex_d9.hex_d0.Thm_GlobalTheory_ThK_FlagPar_act_mul
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_FlagPar_mem_unipCols_iff
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagPar
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d r m : ℕ} {J : Matrix (Fin d) (Fin d) E} {X : Matrix (Fin d) (Fin r) (AE F E)}
  {I : Matrix (Fin d) (Fin m) (AE F E)}
namespace GlobalTheory.ThK.FlagPar
theorem _root_.solution {p n : UA σ J} (hp : p ∈ stabCols σ J X I) (hn : n ∈ unipCols σ J X I) :
    p * n * p⁻¹ ∈ unipCols σ J X I := by
  obtain ⟨A, D, h⟩ := hp
  have := act_mul (act_mul h (mem_unipCols_iff.1 hn)) (act_inv h.1 h.2)
  rw [mul_one, mul_one, mul_inv_cancel, mul_inv_cancel] at this
  exact mem_unipCols_iff.2 this
end GlobalTheory.ThK.FlagPar
