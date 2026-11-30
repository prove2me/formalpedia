-- Prove2me | solution 1 for BN.nonempty_rayleighOnSpanPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:11.861605+00:00
-- url     : https://prove2.me/submissions/e1fa4e43-efe8-4c55-8110-86589644b0ba

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution {i j : n} :
    (rayleighOnSpanPair A i j).Nonempty := by
  refine ⟨Pi.single i (1 : ℝ) ⬝ᵥ A *ᵥ Pi.single i 1,
    Pi.single i (1 : ℝ), Submodule.subset_span (Set.mem_insert _ _), ?_, rfl⟩
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    simp [hk]
end BN
