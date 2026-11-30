-- Prove2me | solution 1 for GlobalTheory.JumpDescent.FilV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:47:29.22856+00:00
-- url     : https://prove2.me/submissions/e3af594b-e5ed-49f7-ada6-f85727e0f4e5

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Theorems.hex_92.hex_ca.Thm_GlobalTheory_JumpDescent_map_mem_FilV
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.JumpDescent
theorem _root_.solution (K K' : FinExt l) (a : ℤ) :
    FilV (P.PD K') (LL := LL) (V := V) a = FilV (P.PD K) (LL := LL) (V := V) a := by
  have key : ∀ K K' : FinExt l,
      FilV (P.PD K) (LL := LL) (V := V) a ≤ FilV (P.PD K') (LL := LL) (V := V) a := by
    intro K K' x hx
    have := map_mem_FilV P K K' a LinearMap.id LinearMap.id (fun b hb => by
      have h : b ∈ (((P.PD K).Fil a : Submodule ↥K.1 P.R.BdR) : Set P.R.BdR) := hb
      rw [P.PD_Fil K K' a] at h
      exact h) x hx
    rwa [AlgebraTensorModule.map_id] at this
  exact le_antisymm (key _ _) (key _ _)
end GlobalTheory.JumpDescent
