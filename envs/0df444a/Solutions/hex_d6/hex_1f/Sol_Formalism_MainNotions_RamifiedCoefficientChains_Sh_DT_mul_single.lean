-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.mul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:20:26.508191+00:00
-- url     : https://prove2.me/submissions/7433c5cf-8cc1-4bdb-acff-b66eab4d0d78

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_46.hex_a6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_transfer
import Theorems.hex_4c.hex_c8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_single_sum
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution (hR : BT.Ring9 W) (T : LocLat G Qp LL O) (i : ZMod n) {r R : ℕ}
    (u : Fin r → W.DD T) (hu : IsBas W T i u) (w : Fin R → W.DD T)
    (C : Fin r → Fin R → PowerSeries O) (hC : ∀ k, u k = ∑ m, at0 W (C k m) • w m)
    (D : Fin R → Fin r → PowerSeries O) (hD : ∀ m, w m = ∑ k, at0 W (D m k) • u k) :
    ∀ k k', ∑ m, C k m * D m k' = (Pi.single k (1 : PowerSeries O) : Fin r → PowerSeries O) k' := by
  intro k
  have h1 : u k = ∑ k', at0 W (∑ m, C k m * D m k') • u k' := by
    conv_lhs => rw [hC k]
    exact BT.transfer W hR T i u (fun k => (hu.1 k).2.1) w (fun m k => at0 W (D m k)) hD D
      (fun _ _ => rfl) (C k)
  obtain ⟨a0, -, ha0⟩ := hu.2 (u k) (hu.1 k).1 (hu.1 k).2
  have e1 := ha0 _ h1
  have e2 := ha0 (Pi.single k 1) (BT.evaluation_single_sum W hR T k u).symm
  intro k'
  exact congrFun (e1.trans e2.symm) k'
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
