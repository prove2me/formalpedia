-- Prove2me | solution 1 for GlobalTheory.BlockSum.hasRelCompl_finset
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:23.798103+00:00
-- url     : https://prove2.me/submissions/f8823d7e-cee7-4e29-a340-8cefb475a329

import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_BlockSum_hasRelCompl_single
import Theorems.hex_22.hex_b2.Thm_GlobalTheory_BlockSum_hasRelCompl_sup
import Theorems.hex_ca.hex_27.Thm_GlobalTheory_BlockSum_blockSub_empty
import Theorems.hex_03.hex_93.Thm_GlobalTheory_BlockSum_blockSub_insert
import Theorems.hex_44.hex_df.Thm_GlobalTheory_BlockSum_blockSub_stable
set_option autoImplicit false
open GlobalTheory.BlockSum
variable {K : Type} [Field K] {Γ : Type} {ι : Type} [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]
theorem solution (ρ : Γ → ι → Matrix n n K) (hblk : ∀ b, BlockHasCompl ρ b)
    (s : Finset ι) :
    HasRelCompl (blockAct ρ) (blockSub (s : Set ι) : Submodule K (ι → n → K)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, blockSub_empty]
    intro W hW hW0
    have hWbot : W = ⊥ := bot_unique hW0
    refine ⟨⊥, ?_, le_rfl, ?_, ?_⟩
    · intro γ v hv
      have hv0 : v = 0 := hv
      change blockAct ρ γ v = 0
      simp [hv0]
    · simp [hWbot]
    · simp [hWbot]
  | @insert b s hb ih =>
    rw [Finset.coe_insert, blockSub_insert]
    exact hasRelCompl_sup (blockSub_stable ρ _) (blockSub_stable ρ _)
      ih (hasRelCompl_single ρ b (hblk b))
