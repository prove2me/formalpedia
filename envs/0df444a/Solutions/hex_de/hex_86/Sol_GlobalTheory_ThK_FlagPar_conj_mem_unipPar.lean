-- Prove2me | solution 1 for GlobalTheory.ThK.FlagPar.conj_mem_unipPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:04.329778+00:00
-- url     : https://prove2.me/submissions/1cfdf786-77c5-4294-853b-9051e3296837

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_dc.hex_ce.Thm_GlobalTheory_ThK_FlagPar_conj_mem_unipCols
import Theorems.hex_ba.hex_f3.Thm_GlobalTheory_ThK_FlagPar_act_of_mem_unipFlag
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
variable {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))} {i : ℕ}
namespace GlobalTheory.ThK.FlagPar
theorem _root_.solution {p n : UA σ W.J} (hp : p ∈ unipFlag σ W H' pl i) (hn : n ∈ unipPar σ W H' pl i) :
    p * n * p⁻¹ ∈ unipPar σ W H' pl i :=
  let ⟨A, h⟩ := act_of_mem_unipFlag hp
  conj_mem_unipCols ⟨A, 1, h⟩ hn
end GlobalTheory.ThK.FlagPar
