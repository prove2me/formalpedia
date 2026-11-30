-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.num2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:53.828989+00:00
-- url     : https://prove2.me/submissions/e66d6f1b-bb48-4f8e-8a9a-1443028ae050

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_55.hex_f2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_TToolAlg_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (l y X : ℕ) (hl : 11 ≤ l) (h : ⌈(X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌉₊ < Formalism.MainNotions.CrystallineLiftingInputs.eY l y) :
    Formalism.MainNotions.CrystallineLiftingInputs.eY l y - ⌈(X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌉₊ + (X - 1) / l ≤ (l - 1) * y := by
  have hA := (Formalism.MainNotions.CrystallineLiftingInputs.TToolAlg_holds.2 l y X 1 0 hl).2.2
  set σ := ⌈(X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌉₊
  set e := Formalism.MainNotions.CrystallineLiftingInputs.eY l y
  have hl' : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hσ : (X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1 ≤ σ := Nat.le_ceil _
  have he : (e : ℝ) < (y : ℝ) * l / ((l : ℝ) - 1) + 1 := by
    have h0 : 0 ≤ (y : ℝ) * l / ((l : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
    exact Nat.ceil_lt_add_one h0
  have hq : (((X - 1) / l : ℕ) : ℝ) ≤ (X : ℝ) / l := by
    calc (((X - 1) / l : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) / l := Nat.cast_div_le
      _ ≤ (X : ℝ) / l := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le X 1
  have hcast : (((l - 1) * y : ℕ) : ℝ) = ((l : ℝ) - 1) * y := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rcases le_total (((l : ℝ) - 1) * y - (X : ℝ) / l) 0 with hm | hm
  · exfalso
    rw [max_eq_left hm] at hA
    have : e ≤ σ := Nat.ceil_le.2 (by linarith)
    omega
  · rw [max_eq_right hm] at hA
    have key : ((e + (X - 1) / l : ℕ) : ℝ) < ((σ + (l - 1) * y + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hcast, Nat.cast_one]
      linarith
    have key' : e + (X - 1) / l < σ + (l - 1) * y + 1 := by exact_mod_cast key
    omega
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
