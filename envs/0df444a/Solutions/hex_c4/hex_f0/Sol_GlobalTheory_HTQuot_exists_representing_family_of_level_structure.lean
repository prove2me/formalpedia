-- Prove2me | solution 1 for GlobalTheory.HTQuot.exists_representing_family_of_level_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:33:58.650371+00:00
-- url     : https://prove2.me/submissions/6923b1c3-e59c-4e87-a44d-61cea3450f52

import Mathlib
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeFinrankLa
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisCoverQuotientFreeFiniteAction
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverTargetGaloisCoverNoetherian
import Definitions.hex_40.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverOfRelAmpleOverQprojNoetherian
import Definitions.hex_b2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsGaloisCoverNoetherianBase
import Definitions.hex_53.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClsDiag
import Definitions.hex_a8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareBundleDescentGaloisCover
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfLocalEqPullback
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackAbelianMapUnique
import Definitions.hex_59.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOActNDescend
import Definitions.hex_35.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSectionsDescend
import Definitions.hex_b3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedBirigidifiedBundleTrivialOnAxesStatement
import Definitions.hex_d5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedBirigidifiedBundleSwapSymmetricStatement
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalDescendsFiniteEtaleGaloisStatement
import Definitions.hex_62.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedPolarisationKernelKilledSameIntegerStatement
import Definitions.hex_1a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiConditionDescendsGaloisCoverStatement
import Definitions.hex_ea.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionDescendsFiniteEtaleGaloisCoverStatement
import Definitions.hex_c8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultiplicitiesGeometricPointsDescendStatement
import Definitions.hex_93.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTateLevelConditionDescendsGaloisCoverStatement
import Definitions.hex_93.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSymplecticLevelFamilyUniversalProper
import Definitions.hex_50.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticSimilitudeActionOnLevelFamilyStatement
import Definitions.hex_0c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSimilitudeFixingPointEqOneStatement
import Definitions.hex_21.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticLevelOverCyclotomicStatement
import Definitions.hex_2a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSymplecticSimilitudeClassifyingMapsStatement
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorModuliMapDescendsGaloisCoverStatement
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentingFamilyOfAuxiliaryRepresentatio
import Theorems.hex_ca.hex_68.Thm_GlobalTheory_HTQuot_exists_repFam_of_levelCover
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d6.hex_9a.Thm_GlobalTheory_T_exists_local_symplecticSimilitude_classifyingMaps
import Theorems.hex_06.hex_ee.Thm_GlobalTheory_T_exists_symplecticSimilitude_action_on_levelFamily
import Theorems.hex_8d.hex_11.Thm_GlobalTheory_T_harrisTaylor_similitude_fixing_point_eq_one
import Theorems.hex_e8.hex_c4.Thm_GlobalTheory_T_symplectic_level_over_cyclotomic
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.HTQuot
namespace GlobalTheory.HTQuot
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N M e : ℕ), 3 ≤ N → N.Coprime p → 3 ≤ M → Odd M → M.Coprime p → e.Coprime p → M.Coprime e → (∀ f : D.La →ₗ[ℤ] ℤ, ∃ x, D.EF x = e • f) → HasLevelStructureOfLevel b N (Module.finrank ℤ D.La / 2) M → ∃ F : RepFam b N, IsQProjOver F.s := by
  intro p _ D R _ _ b N M e hN hNp hM hodd hMp hep hMe hperf hrep
  obtain ⟨X, s, s₁, u, lev, hlev, hq, huniv⟩ := hrep
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨ρ, h1, hmul, hact⟩ := GlobalTheory.T.exists_symplecticSimilitude_action_on_levelFamily p D R b N _ M (by omega) X s s₁ u lev hlev huniv
  exact exists_repFam_of_levelCover p D R b N hN hNp X s u _ ρ hq h1 hmul (fun a => (hact a).1)
    (fun a => let ⟨m, _⟩ := (hact a).2.2; ⟨m⟩)
    (GlobalTheory.T.harrisTaylor_similitude_fixing_point_eq_one p D R b N _ M hN hNp (by omega) X s s₁ u lev hlev ρ hact)
    (GlobalTheory.T.symplectic_level_over_cyclotomic p D R b N M e hN hNp hM hodd hMp hep hMe hperf X s s₁ u lev hlev huniv ρ hact)
    (GlobalTheory.T.exists_local_symplecticSimilitude_classifyingMaps p D R b N _ M hN hNp hM hodd hMp X s s₁ u lev hlev huniv ρ hact)
end GlobalTheory.HTQuot
