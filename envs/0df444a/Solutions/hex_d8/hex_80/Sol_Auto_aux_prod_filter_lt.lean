-- Prove2me | solution 1 for Auto.aux_prod_filter_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:55.123722+00:00
-- url     : https://prove2.me/submissions/40532db7-d131-479a-9187-fc38eb914146

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (f : Fin k → ℝ) (g : ℕ → ℝ)
    (hg : ∀ m (hm : m < k), g m = f ⟨m, hm⟩) (i : Fin k) :
    (∏ m ∈ Finset.univ.filter (fun m => m < i), f m) =
      ∏ m ∈ Finset.range i.1, g m := by
  classical
  apply Finset.prod_bij (fun m _ => m.1)
  · intro m hm
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hm).2)
  · intro m₁ hm₁ m₂ hm₂ h
    exact Fin.ext h
  · intro m hm
    let q : Fin k := ⟨m, lt_trans (Finset.mem_range.mp hm) i.2⟩
    refine ⟨q, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩
  · intro m hm
    have hm' : m.1 < k := lt_trans (Finset.mem_filter.mp hm).2 i.2
    simpa using (hg m.1 hm').symm
end Auto
