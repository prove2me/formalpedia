-- Prove2me | solution 1 for KKPSpectral.BN.nonempty_rayleighOnSpanPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:36.944613+00:00
-- url     : https://prove2.me/submissions/c510101b-c020-4590-aa77-663b8c339070

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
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
