-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.sq_mapH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:47.913115+00:00
-- url     : https://prove2.me/submissions/d9d76d27-add7-4c77-9bd1-99fd98126e8d

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_CompanionTheory_CosieveBC_cls_congr
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
namespace GlobalTheory.CompanionTheory.CosieveBC
theorem _root_.solution {A : Cx.{w} R} {B : Cx.{w} R} {A' : Cx.{w'} R'} {B' : Cx.{w'} R'} (f : Cx.Hom A B (RingHom.id R))
    (f' : Cx.Hom A' B' (RingHom.id R')) (φ : Cx.Hom A A' σ) (ψ : Cx.Hom B B' σ)
    (c : ∀ k x, ψ.f k (f.f k x) = f'.f k (φ.f k x)) (k : ℕ) (z : A.H k) :
    f'.mapH k (φ.mapH k z) = ψ.mapH k (f.mapH k z) := by
  obtain ⟨a, ha, rfl⟩ := clsSurj z
  have c1 := cyc φ a ha
  have c2 := cyc f a ha
  rw [mapH_cls' φ a ha c1, mapH_cls' f' _ c1 (cyc f' _ c1), mapH_cls' f a ha c2, mapH_cls' ψ _ c2 (cyc ψ _ c2)]
  exact cls_congr (c k a).symm _ _
end GlobalTheory.CompanionTheory.CosieveBC
