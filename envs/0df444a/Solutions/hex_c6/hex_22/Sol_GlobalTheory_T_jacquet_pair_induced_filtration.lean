-- Prove2me | solution 1 for GlobalTheory.T.jacquet_pair_induced_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:13.192393+00:00
-- url     : https://prove2.me/submissions/221718df-a9af-4ed2-957f-a859f6757ae2

import Mathlib
import Definitions.hex_c3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltration
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_57.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltrationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_08.hex_43.Thm_GlobalTheory_IndJacBlock_jacquet_cells
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (d : ℕ) (h2 : 2 ≤ d) (b : Fin 2 → ℕ) (hb : b 0 + b 1 = d) (χ : Fin 2 → kˣ →* ℂˣ),
    (∀ j, IsSmoothChar (χ j)) →
    ∃ (M : ℕ) (S : Fin (M + 1) → Submodule ℂ (Jacquet (pairInd k b hb χ) (unipRad k (place3 h2))))
      (r r' : Fin M → Fin 2),
      Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last M) = ⊤ ∧ (∀ s t, r s = r t → r' s = r' t → s = t) ∧
      ∀ t, ∀ v ∈ S t.succ, ∀ p : kˣ × kˣ,
        jac (place3 h2) (pairInd k b hb χ) (tor3 k d p) v - cellChar₂ k b χ (r t) (r' t) p • v ∈ S t.castSucc := by
  first | exact @GlobalTheory.IndJacBlock.jacquet_cells | exact GlobalTheory.IndJacBlock.jacquet_cells | (intros; apply GlobalTheory.IndJacBlock.jacquet_cells <;> assumption)
end _root_.GlobalTheory.T
