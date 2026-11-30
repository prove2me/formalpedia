-- Prove2me | solution 1 for GlobalTheory.SmGL.BlockRename.modExp_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:16.048938+00:00
-- url     : https://prove2.me/submissions/07cd6935-4339-4931-8220-5bb154587d89

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquiv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.BlockRename
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {γ γ' n : Type} [Fintype γ] [LinearOrder γ] [Fintype γ'] [LinearOrder γ'] [Fintype n] [DecidableEq n]
  {f : γ' → γ} {m : γ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
omit [∀ c, DecidableEq (m c)]
namespace GlobalTheory.SmGL.BlockRename
theorem _root_.solution (hf : StrictMono f) (hs : Function.Surjective f) (c' : γ') :
    modExp (fun c' => m (f c')) c' = modExp m (f c') := by
  unfold modExp
  let E := Equiv.ofBijective f ⟨hf.injective, hs⟩
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv E _ _ fun b => if_congr hf.lt_iff_lt.symm rfl rfl
  · rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv E _ _ fun b => if_congr hf.lt_iff_lt.symm rfl rfl
end GlobalTheory.SmGL.BlockRename
