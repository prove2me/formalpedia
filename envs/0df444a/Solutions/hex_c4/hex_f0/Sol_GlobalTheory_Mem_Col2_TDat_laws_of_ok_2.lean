-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TDat.laws_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:14.89259+00:00
-- url     : https://prove2.me/submissions/1977429c-8758-4655-aa86-635a62a27902

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_ff.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLevelStructureDataRanksModPrimeStatement
import Definitions.hex_aa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLawsStatement
import Definitions.hex_45.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClassesStatement
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClassStatement
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkAlt
import Theorems.hex_f6.hex_b1.Thm_GlobalTheory_T_diamond_action_on_hermitianChartClasses
import Theorems.hex_1a.hex_20.Thm_GlobalTheory_T_levelFunctional_dilated_class
import Theorems.hex_fa.hex_06.Thm_GlobalTheory_T_levelFunctional_levelVector_laws
import Theorems.hex_45.hex_d4.Thm_GlobalTheory_T_primeLevelStructureData_ranks_mod_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
set_option maxHeartbeats 1600000
namespace GlobalTheory.Mem.Col2
namespace TDat
theorem _root_.solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
    {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → A.Laws T := by
  intro E K _ _ _ _ n S ST A T hS hA
  have h1 := GlobalTheory.T.primeLevelStructureData_ranks_mod_prime A T hS hA
  have h2 := GlobalTheory.T.levelFunctional_levelVector_laws A T hS hA
  have h3 := GlobalTheory.T.diamond_action_on_hermitianChartClasses A T hS hA
  have h4 := GlobalTheory.T.levelFunctional_dilated_class A T hS hA
  exact ⟨h1.1, h1.2, h2.2.1, h2.2.2, h3.1, h3.2.1, h4, h3.2.2⟩
end TDat
end GlobalTheory.Mem.Col2
