-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.les_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:47.211777+00:00
-- url     : https://prove2.me/submissions/7f8603ff-a00b-4fa8-814f-2c8c67150a47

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
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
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
theorem _root_.solution {A B D : ι → Cx.{w} R} {A' B' D' : Cx.{w'} R'}
    (f : ∀ i, Cx.Hom (A i) (B i) (RingHom.id R)) (g : ∀ i, Cx.Hom (B i) (D i) (RingHom.id R))
    (f' : Cx.Hom A' B' (RingHom.id R')) (g' : Cx.Hom B' D' (RingHom.id R'))
    (hf : ∀ i n, Function.Injective ((f i).f n)) (hfg : ∀ i n, Function.Exact ((f i).f n) ((g i).f n))
    (hg : ∀ i n, Function.Surjective ((g i).f n))
    (hf' : ∀ n, Function.Injective (f'.f n)) (hfg' : ∀ n, Function.Exact (f'.f n) (g'.f n))
    (hg' : ∀ n, Function.Surjective (g'.f n))
    (φA : ∀ i, N i → Cx.Hom (A i) A' σ) (φB : ∀ i, N i → Cx.Hom (B i) B' σ) (φD : ∀ i, N i → Cx.Hom (D i) D' σ)
    (c1 : ∀ i m k x, (φB i m).f k ((f i).f k x) = f'.f k ((φA i m).f k x))
    (c2 : ∀ i m k x, (φD i m).f k ((g i).f k x) = g'.f k ((φB i m).f k x)) :
    ∃ (δ : ∀ i k, (D i).H k →ₗ[R] (A i).H (k + 1)) (δ' : ∀ k, D'.H k →ₗ[R'] A'.H (k + 1)),
      (∀ i, Function.Injective ((f i).mapH 0)) ∧ (∀ i k, Function.Exact ((f i).mapH k) ((g i).mapH k)) ∧
      (∀ i k, Function.Exact ((g i).mapH k) (δ i k)) ∧ (∀ i k, Function.Exact (δ i k) ((f i).mapH (k + 1))) ∧
      Function.Injective (f'.mapH 0) ∧ (∀ k, Function.Exact (f'.mapH k) (g'.mapH k)) ∧
      (∀ k, Function.Exact (g'.mapH k) (δ' k)) ∧ (∀ k, Function.Exact (δ' k) (f'.mapH (k + 1))) ∧
      ∀ i m k z, δ' k ((φD i m).mapH k z) = (φA i m).mapH (k + 1) (δ i k z) := by
  have L := fun i => CrystallineSemistableComparison.P.les (f i) (g i) (hf i) (hfg i) (hg i)
  choose δ hδ i0 e1 e2 e3 using L
  obtain ⟨δ', hδ', i0', e1', e2', e3'⟩ := CrystallineSemistableComparison.P.les f' g' hf' hfg' hg'
  refine ⟨δ, δ', i0, e1, e2, e3, i0', e1', e2', e3', fun i m k z => ?_⟩
  obtain ⟨d, hd, rfl⟩ := clsSurj z
  obtain ⟨y, rfl⟩ := hg i k d
  obtain ⟨x, hx⟩ := conn_ex (f i) (g i) (hfg i) y hd
  have hxc := conn_cyc (f i) (hf i) y x hx
  rw [hδ i k y x hd hxc hx, mapH_cls' (φA i m) _ hxc (cyc _ _ hxc)]
  have h2 : D'.d k (g'.f k ((φB i m).f k y)) = 0 := by
    rw [← c2]
    exact cyc _ _ hd
  have e : (φD i m).mapH k ((D i).cls ((g i).f k y) hd) = D'.cls (g'.f k ((φB i m).f k y)) h2 := by
    rw [mapH_cls' _ _ hd (cyc _ _ hd)]
    exact cls_congr (c2 i m k y) _ _
  rw [e]
  refine hδ' k _ _ h2 _ ?_
  rw [← c1, hx, (φB i m).comm]
end GlobalTheory.CompanionTheory.CosieveBC
