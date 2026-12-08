-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.evAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:27.265841+00:00
-- url     : https://prove2.me/submissions/e3f78e1a-30cf-4d62-b4fb-37abdbb78332

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
variable {ι : Type} [LinearOrder ι] {A : Type} [CommRing A]
  {P : Finset ι → Type} [∀ S, AddCommGroup (P S)] [∀ S, Module A (P S)]
  [∀ S, Module (MvPolynomial ι A) (P S)] [∀ S, IsScalarTower A (MvPolynomial ι A) (P S)]
  (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S')
theorem solution (i : ι) (I : Finset ι) (hi : i ∈ I) (m : glue res) :
    evAt res i I hi m = res {i} I (Finset.singleton_subset_iff.2 hi) (m.1 i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold evAt; try unfold res; try unfold Finset.singleton_subset_iff; first | rfl | simp_all | ring | omega | grind | aesop)
