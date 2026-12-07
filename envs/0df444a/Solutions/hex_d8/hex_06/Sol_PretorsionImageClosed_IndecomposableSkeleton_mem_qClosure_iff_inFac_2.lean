-- Prove2me | solution 2 for PretorsionImageClosed.IndecomposableSkeleton.mem_qClosure_iff_inFac
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:48.096641+00:00
-- url     : https://prove2.me/submissions/4ddb985d-3736-47df-a1b9-15551c23ad89

module
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Definitions.hex_9d.hex_37.Def_PretorsionImageClosed_IndecomposableClosures_Presentations
public import Definitions.hex_f5.hex_5d.Def_PretorsionImageClosed_Modules_FiniteModules
public import Definitions.hex_77.hex_8d.Def_PretorsionImageClosed_IndecomposableClosures_ModuleTraces
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {ι : Type v} (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance]
  HasFiniteBiproducts.of_hasFiniteCoproducts
theorem solution (S : Set ι) (j : ι) :
    j ∈ σ.qClosure S ↔ σ.InFac S (σ.obj j) := by 
  exact Iff.rfl
