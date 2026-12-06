-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KIso.thick_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:10:40.670082+00:00
-- url     : https://prove2.me/submissions/f906e39a-5370-4939-952d-c63df2920857

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltrationStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequenceStatement
import Definitions.hex_86.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFiniteStatement
import Definitions.hex_79.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishesStatement
import Definitions.hex_2b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCoverStatement
import Definitions.hex_67.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCoverStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_ae.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphismStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Theorems.hex_5d.hex_85.Thm_GlobalTheory_CompanionTheory_KIso_restrict_bij
import Theorems.hex_78.hex_99.Thm_GlobalTheory_CompanionTheory_KIso_glob_vanish
import Theorems.hex_c3.hex_bd.Thm_GlobalTheory_CompanionTheory_KIso_all_top
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_T_cech_refinement_cohomology_bijective
import Theorems.hex_50.hex_dc.Thm_GlobalTheory_T_filtered_cohomology_restriction_bijective
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KIso
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
local notation "LL" => nlFun (dividedPowersBot K) 0 X q (Ideal.Quotient.mk ⊥)
local notation "TFs" => (TF 1 : ℕ → ObjectProperty (Thick (nlFun (dividedPowersBot K) 0 X q (Ideal.Quotient.mk ⊥))))
namespace GlobalTheory.CompanionTheory.KIso
theorem _root_.solution (hG : KH.LocGr) (hP : KH.PolyTf) (hV : KH.GlobVanSt) (U : Cov q) (r : ℕ) (hd : ∀ α, U.d α < r)
    (j : ℕ) : Subsingleton (CH.H (sq (thFil LL (r : ℤ)) (thFil LL ((r : ℤ) + 1))) j) := by
  have h1 : St (TFs (r + 1)) {⊤} ≤ St (⊤ : ObjectProperty (Thick LL)) {⊤} := fun T h => ⟨trivial, h.2⟩
  have h2 : St (TFs (r + 1)) (Set.range U.U) ≤ St (TFs (r + 1)) {⊤} := fun T h => ⟨h.1, ⊤, rfl, inU_top T⟩
  have hc : ∀ W ∈ ({⊤} : Set X.Opens), W ≤ sSup (Set.range U.U) := by
    intro W hW
    rw [Set.mem_singleton_iff.1 hW, sSup_range, U.cover]
  have b1 := GlobalTheory.T.filtered_cohomology_restriction_bijective (⊤ : ObjectProperty (Thick LL)) 1 (r + 1) (Or.inl ⟨rfl, rfl⟩) {⊤} h1 (r : ℤ) ((r : ℤ) + 1)
    (by push_cast; omega) j
  have b2 := (GlobalTheory.T.cech_refinement_cohomology_bijective (TFs (r + 1)) (Or.inl ⟨rfl, 1, r + 1, rfl⟩) (Set.range U.U) {⊤} h2 hc j).1 (r : ℤ) ((r : ℤ) + 1)
  have b0 := restrict_bij (sq (thFil LL (r : ℤ)) (thFil LL ((r : ℤ) + 1))) (St (⊤ : ObjectProperty (Thick LL)) {⊤})
    (all_top q) j
  have : Subsingleton (CH.H (sq (sFil (St (TFs (r + 1)) (Set.range U.U)) (r : ℤ))
      (sFil (St (TFs (r + 1)) (Set.range U.U)) ((r : ℤ) + 1))) j) :=
    glob_vanish q hG hP hV U r (r + 1) hd le_rfl j
  exact (b2.1.comp (b1.1.comp b0.1)).subsingleton
end GlobalTheory.CompanionTheory.KIso
