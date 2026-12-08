-- Prove2me | solution 3 for PretorsionImageClosed.IndecomposableSkeleton.mem_qClosure_iff_inFac
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:10.476416+00:00
-- url     : https://prove2.me/submissions/28c83d3c-0251-480a-873d-e506ea740560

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold qClosure; try unfold InFac; try unfold obj; first | tauto | simp_all | grind | aesop)
