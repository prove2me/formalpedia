-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.exponent_bound_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:21.836914+00:00
-- url     : https://prove2.me/submissions/446547e6-f331-4cea-b41b-46b56319be68

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (l H bc bc1 S η : ℕ) (hl : 11 ≤ l) (hH1 : bc + S + η ≤ H) (hH2 : bc1 + S ≤ H)
    (hb1 : 1 ≤ bc1) (hby : (bc : ℝ) / l ≤ ((bc1 + S : ℕ) : ℝ)) :
    (((⌈((2 * bc + S + η : ℕ) : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌉₊ + h2cp l (bc1 + S) bc : ℕ)) : ℝ) ≤
      Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l H + ((bc1 + S : ℕ) : ℝ) - (bc : ℝ) / (l : ℝ) + Formalism.MainNotions.RamifiedCoefficientChains.lam l H + 3 := by
  have hl' : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hsq : (0 : ℝ) < ((l : ℝ) - 1) ^ 2 := by positivity
  set y : ℕ := bc1 + S with hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hyH : (y : ℝ) ≤ 2 * (H : ℝ) := by
    have : (y : ℝ) ≤ H := by exact_mod_cast hH2
    linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  have hlog0 : 0 ≤ Real.logb (l : ℝ) (y : ℝ) := Real.logb_nonneg (by linarith) hy1
  have hlogle : Real.logb (l : ℝ) (y : ℝ) ≤ Real.logb (l : ℝ) (2 * (H : ℝ)) :=
    Real.logb_le_logb_of_le (by linarith) (by linarith) hyH
  have hX : ((2 * bc + S + η : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
    have : (2 * bc + S + η : ℕ) ≤ 2 * H := by omega
    exact_mod_cast this
  have hσ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((2 * bc + S + η : ℕ) : ℝ) / ((l : ℝ) - 1) ^ 2 + 1 by positivity)
  have hσ2 : ((2 * bc + S + η : ℕ) : ℝ) / ((l : ℝ) - 1) ^ 2 ≤ 2 * (H : ℝ) / ((l : ℝ) - 1) ^ 2 :=
    div_le_div_of_nonneg_right hX hsq.le
  have hr0 : 0 ≤ (y : ℝ) - (bc : ℝ) / (l : ℝ) + 2 + Real.logb (l : ℝ) (y : ℝ) := by linarith
  have hc := Nat.ceil_lt_add_one hr0
  unfold h2cp
  unfold Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ Formalism.MainNotions.RamifiedCoefficientChains.lam
  push_cast at hσ hσ2 ⊢
  linarith
end Formalism.MainNotions.N.Pv.LocalLengthBound
