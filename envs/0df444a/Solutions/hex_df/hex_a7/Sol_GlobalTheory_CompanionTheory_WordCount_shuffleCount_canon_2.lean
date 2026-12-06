-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WordCount.shuffleCount_canon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:16.90087+00:00
-- url     : https://prove2.me/submissions/79b62e72-0352-464a-9032-0594bde7b5b2

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_8a.hex_bb.Thm_GlobalTheory_CompanionTheory_WordCount_shuffleCount_eq_T_reverse
import Theorems.hex_80.hex_14.Thm_GlobalTheory_CompanionTheory_WordCount_T_canon
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.WordCount
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {h : ℕ} (Γ : Fin h → Segment k) (hc : IsCanon Γ) :
    shuffleCount (List.ofFn fun i => decWord (Γ i)).flatten (fun i => decWord (Γ i)) =
      ∏ i, (Finset.univ.filter fun j : Fin h => j ≤ i ∧ Γ j = Γ i).card := by
  rw [shuffleCount_eq_T_reverse]
  have hD : (fun i => (decWord (Γ i)).reverse) = fun i => List.ofFn (Γ i).term := by
    funext i
    exact List.reverse_reverse (List.ofFn (Γ i).term)
  rw [hD]
  exact T_canon Γ hc
end GlobalTheory.CompanionTheory.WordCount
