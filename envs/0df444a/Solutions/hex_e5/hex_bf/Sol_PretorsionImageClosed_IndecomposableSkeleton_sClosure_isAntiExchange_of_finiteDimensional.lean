-- Prove2me | solution 1 for PretorsionImageClosed.IndecomposableSkeleton.sClosure_isAntiExchange_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T06:55:11.272805+00:00
-- url     : https://prove2.me/submissions/d09a3e4a-8051-4937-8e25-a129f6a423bf

module
public import Definitions.hex_f8.hex_02.Def_PretorsionImageClosed_IndecomposableClosures_QuotientAntiExchange
public import Definitions.hex_77.hex_1f.Def_PretorsionImageClosed_IndecomposableClosures_SubmoduleAntiExchange
public import Theorems.hex_f4.hex_ca.Thm_PretorsionImageClosed_IndecomposableSkeleton_sClosure_isAntiExchange
public import Theorems.hex_5b.hex_c2.Thm_PretorsionImageClosed_isArtinianRing_moduleEnd_of_finiteDimensional


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {ι : Type v} (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance]
  HasFiniteBiproducts.of_hasFiniteCoproducts
namespace PretorsionImageClosed.IndecomposableSkeleton
theorem _root_.solution
    {K : Type*} [Field K] [Algebra K R]
    [∀ i : ι, Module K (σ.obj i)]
    [∀ i : ι, IsScalarTower K R (σ.obj i)]
    [∀ i : ι, FiniteDimensional K (σ.obj i)] :
    σ.sClosure.IsAntiExchange := by
  letI : ∀ i : ι,
      IsArtinianRing (Module.End R (σ.obj i)) :=
    fun i ↦
      PretorsionImageClosed.isArtinianRing_moduleEnd_of_finiteDimensional
        (K := K) (B := R) (M := σ.obj i)
  exact sClosure_isAntiExchange σ
end PretorsionImageClosed.IndecomposableSkeleton
