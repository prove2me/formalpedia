-- Prove2me | Theorems.hex_46.hex_ae.Thm_PretorsionImageClosed_IndecomposableSkeleton_inSub_iff_reject_eq_bot
-- name    : PretorsionImageClosed.IndecomposableSkeleton.inSub_iff_reject_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:18:33.080821+00:00
-- url     : https://prove2.me/theorems/46ae2aa6-1a5e-49eb-a1ab-82ba11948591
-- title:
--   Indecomposable Skeleton: in Sub iff reject eq bot
-- statement:
--   For finite-length modules, submodule generation is exactly reject
--   vanishing.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L517-L522
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L517-L522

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

theorem PretorsionImageClosed.IndecomposableSkeleton.inSub_iff_reject_eq_bot
    (S : Set ι) (X : FGModuleCat.{w} R)
    (hX : IsFiniteLength R X) :
    σ.InSub S X ↔ σ.reject S X = ⊥ := by sorry
