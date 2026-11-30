-- Prove2me | Theorems.hex_45.hex_1d.Thm_GlobalTheory_SmGL_BlockRename_deltaHalf_rename
-- name    : GlobalTheory.SmGL.BlockRename.deltaHalf_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:20.724774+00:00
-- url     : https://prove2.me/theorems/451d87ff-15cc-59a0-87f6-05d8069ba7af
-- title:
--   Block Rename: delta Half rename
-- statement:
--   The Block Rename construction uses the delta Half rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionProductBlockRenamingEquiv.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionProductBlockRenamingEquiv.lean#L42-L46

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquiv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.SmGL.BlockRename.deltaHalf_rename (hf : StrictMono f) (hs : Function.Surjective f) (g : Levi k m) :
    deltaHalf k (fun c' => m (f c')) (fun c' => g (f c')) = deltaHalf k m g := by sorry
