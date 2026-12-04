-- Prove2me | Theorems.hex_3d.hex_31.Thm_GlobalTheory_BCT_Peel_exists_decomp
-- name    : GlobalTheory.BCT.Peel.exists_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:36.760614+00:00
-- url     : https://prove2.me/theorems/3d317105-b71c-58eb-92ff-eb6517340977
-- title:
--   Peel: exists decomp
-- statement:
--   The Peel construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L79-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L79-L110

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {H X V W : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

theorem GlobalTheory.BCT.Peel.exists_decomp (σ : Representation ℂ H W) [σ.IsIrreducible] (τ : Representation ℂ H X) (ρ : Representation ℂ H V)
    (j : τ.IntertwiningMap ρ) (hj : Function.Injective j.toLinearMap)
    (h : ∀ x, j.toLinearMap x ∈ LocUniq.isoPart σ ρ) :
    ∃ (ι : Type) (s : ι → σ.IntertwiningMap τ) (p : ι → τ.IntertwiningMap σ),
      (∀ i i' w, (p i).toLinearMap ((s i').toLinearMap w) = if i' = i then w else 0) ∧
      ∀ x, (∀ i, (p i).toLinearMap x = 0) → x = 0 := by sorry
