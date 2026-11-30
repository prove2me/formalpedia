-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.exists_invariant_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:15.724473+00:00
-- url     : https://prove2.me/submissions/fc3c433a-2c1d-40d2-8fd2-5e32636d6cfc

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_00.hex_ea.Thm_P2M_Formalism_MainNotions_LiftingTheory_unit_mul_pi_pow_left_cancel__c0572d02e4fe
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair lagrange_and_w_all)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (k : ℕ) (π₁ π₂ : LetA O n) (h₁ : π₁ ∈ W.AΔ)
    (h₂ : π₂ ∈ W.AΔ) (w₁ w₂ : (LetA O n)ˣ) (e₁ : π₁ = (w₁ : LetA O n) * letπ ^ k)
    (e₂ : π₂ = (w₂ : LetA O n) * letπ ^ k) : ∃ c ∈ W.AΔ, π₁ = π₂ * c := by
  have e : π₁ = π₂ * (((w₂⁻¹ : (LetA O n)ˣ) : LetA O n) * (w₁ : LetA O n)) := by
    rw [e₁, e₂]
    calc (w₁ : LetA O n) * letπ ^ k
        = ((w₂ : LetA O n) * ((w₂⁻¹ : (LetA O n)ˣ) : LetA O n)) * ((w₁ : LetA O n) * letπ ^ k) := by
          rw [Units.mul_inv, one_mul]
      _ = _ := by ring
  refine ⟨_, fun δ hδ => ?_, e⟩
  apply unit_mul_pi_pow_left_cancel' w₂ k
  rw [← e₂]
  have h := h₁ δ hδ
  rw [e, map_mul, h₂ δ hδ] at h
  exact h
end Formalism.MainNotions.LiftingTheory
