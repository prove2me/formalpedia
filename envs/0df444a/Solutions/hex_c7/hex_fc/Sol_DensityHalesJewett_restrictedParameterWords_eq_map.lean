-- Prove2me | solution 1 for DensityHalesJewett.restrictedParameterWords_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:50:09.799461+00:00
-- url     : https://prove2.me/submissions/e08a272b-6d94-4e01-b684-ab203fc7d881

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution (k m : ℕ) :
    restrictedParameterWords k m =
      Finset.univ.map (Function.Embedding.piCongrRight fun _ : Fin m ↦
        (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))) := by
  classical
  ext x
  simp only [restrictedParameterWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map]
  constructor
  · intro hx
    let y : Fin m → Fin k := fun c ↦ (x c).castPred (hx c)
    refine ⟨y, ?_⟩
    funext c
    exact Fin.castSucc_castPred (x c) (hx c)
  · rintro ⟨y, rfl⟩ c
    exact Fin.castSucc_ne_last (y c)
end DensityHalesJewett
