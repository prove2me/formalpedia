-- Prove2me | solution 1 for BSLambda.gram_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:22:01.906264+00:00
-- url     : https://prove2.me/submissions/243564c3-a03d-4b5b-ab01-d62fa72fe0fc

module
public import Definitions.hex_7a.hex_b8.Def_LeanPool_BlockSpectralSensitivity_Defs_Spectral
public import Definitions.hex_83.hex_90.Def_LeanPool_BlockSpectralSensitivity_Spectral_SchurTest
public import Definitions.hex_fa.hex_08.Def_LeanPool_BlockSpectralSensitivity_Spectral_Bipartite
public import Theorems.hex_2a.hex_03.Thm_BSLambda_gram_apply
public import Theorems.hex_06.hex_6c.Thm_BSLambda_card_nbrs
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_49.hex_94.Thm_BSLambda_mem_nbrs
public import Theorems.hex_67.hex_7a.Thm_BSLambda_sum_adj_row
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.card_nbrs
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.sum_adj_row
attribute [local simp] BSLambda.zeroInput_apply



set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BSLambda
theorem _root_.solution (f : Input V → Bool) (x : Ones f) : gram f x x = (sensAt f x.1 : ℝ) := by
  rw [gram_apply, ← card_nbrs]
  norm_cast
  refine Finset.card_bij (fun z _ ↦ (z : Input V)) ?_ (fun _ _ _ _ hab ↦ Subtype.ext hab) ?_
  · intro z hz
    rw [Finset.mem_filter_univ] at hz
    refine mem_nbrs.mpr ⟨hz.1, ?_⟩
    simp [x.2, z.2]
  · intro y hy
    rw [mem_nbrs] at hy
    refine ⟨⟨y, ?_⟩, ?_, rfl⟩
    · simpa [x.2] using hy.2
    · simpa using hy.1
end BSLambda
