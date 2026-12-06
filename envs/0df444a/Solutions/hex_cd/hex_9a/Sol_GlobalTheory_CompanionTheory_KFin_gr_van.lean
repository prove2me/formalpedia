-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.gr_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:02:16.98457+00:00
-- url     : https://prove2.me/submissions/d7ce4b1b-fd0a-4714-ad57-6a9a10e6a7a8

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
import Definitions.hex_8a.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamFiniteAndFiltrationBounded
import Theorems.hex_de.hex_a1.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_inter
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.KFin
theorem _root_.solution (hVan : KH.GlobVanSt) (hAff : KH.GrAff) [Smooth q] (U : Cov q) (s r : ℕ) (hr : r < s) (j : ℕ) (hj : j < r) :
    Subsingleton (HQ (KS q s (Set.range U.U)) r ((r : ℤ) + 1) j) :=
  (hVan (sq (thFil (smFun X q) r) (thFil (smFun X q) ((r : ℤ) + 1))) (TF 1 s) U.U r).1
    (fun S hS j' hj' => hAff q _ (U.inter S hS) s r j' hr (by omega)) j hj
end GlobalTheory.CompanionTheory.KFin
