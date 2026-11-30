-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.bal_mapH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:43.617241+00:00
-- url     : https://prove2.me/submissions/51d3bb58-a74f-4dce-97d3-818622ab1354

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_CompanionTheory_CosieveBC_cls_congr
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_3e.hex_51.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_add
import Theorems.hex_6d.hex_01.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_smul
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
theorem _root_.solution {K : ι → Cx.{w} R} {K' : Cx.{w'} R'} {φ : ∀ i, N i → Cx.Hom (K i) K' σ} (h : Lin φ) (j : ℕ) :
    Bal R (N := N) (M := fun i => (K i).H j) (P := K'.H j) fun i n x => (φ i n).mapH j x := by
  refine ⟨fun i n n' x => ?_, fun i n x x' => map_add _ _ _, fun i r n x => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := clsSurj x
    have c1 := cyc (φ i n) a ha
    have c2 := cyc (φ i n') a ha
    beta_reduce
    rw [mapH_cls' _ a ha (cyc _ a ha), mapH_cls' _ a ha c1, mapH_cls' _ a ha c2,
      ← cls_add _ _ c1 c2 (by rw [map_add, c1, c2, add_zero])]
    exact cls_congr (h.1 i n n' j a) _ _
  · obtain ⟨a, ha, rfl⟩ := clsSurj x
    have c1 := cyc (φ i n) a ha
    beta_reduce
    rw [map_smulₛₗ, mapH_cls' _ a ha (cyc _ a ha), mapH_cls' _ a ha c1,
      ← cls_smul _ _ c1 (by rw [map_smul, c1, smul_zero])]
    exact cls_congr (h.2 i r n j a) _ _
end GlobalTheory.CompanionTheory.CosieveBC
