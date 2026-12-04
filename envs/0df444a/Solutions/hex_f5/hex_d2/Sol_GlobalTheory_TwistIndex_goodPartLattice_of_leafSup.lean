-- Prove2me | solution 1 for GlobalTheory.TwistIndex.goodPartLattice_of_leafSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:57:51.121718+00:00
-- url     : https://prove2.me/submissions/dfb08d03-3f0d-471a-a730-c083549d6c95

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistIndex
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df}
  {P : Type} [Group P] [Finite P] {oc : OnConst}
namespace GlobalTheory.TwistIndex
theorem _root_.solution {O : OnObj S P oc} (h : LeafSup O) : GoodPartLattice O := fun j => by
  obtain ⟨h1, h2⟩ := (h j).1
  refine ⟨h1.of_le inf_le_left, le_antisymm (Submodule.span_le.2 fun x hx => hx.2) fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 K)) K _ x (h2.ge Submodule.mem_top)
  rw [Submodule.span_eq] at hc
  have c0 : algebraMap (𝓞 K) K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (nonZeroDivisors.coe_ne_zero c)
  rw [← inv_smul_smul₀ c0 x, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hc, ((O.Zg j).restrictScalars (𝓞 K)).smul_mem _ hx⟩)
end GlobalTheory.TwistIndex
