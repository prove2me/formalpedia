-- Prove2me | solution 2 for GlobalTheory.RowBLong.logb_le_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T03:11:59.443141+00:00
-- url     : https://prove2.me/submissions/fa778a20-eaaa-4b4b-b6fb-5be23e847477

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_29.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IsTwistedDualOfGaloisRep
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Definitions.hex_b3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundAtPlaceOfLatticeColengthBoundStatement
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LongOrbitsRowColengthInertLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.RowBLong
theorem solution {l : ℕ} (hl : 11 ≤ l) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Real.logb l H ≤ H / ((l : ℝ) - 1) ^ (j + 1) + ((j : ℝ) + 1) := by
  have hl' : (11:ℝ) ≤ l := by exact_mod_cast hl
  have hc1 : (1:ℝ) ≤ (l:ℝ) - 1 := by linarith
  have hcpos : 0 < ((l : ℝ) - 1) ^ (j + 1) := by positivity
  have hlogl : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rcases hH.eq_or_lt with h0 | hpos
  · subst h0; simp; positivity
  · set c : ℝ := ((l : ℝ) - 1) ^ (j + 1) with hc
    have hx : 0 < H / c := div_pos hpos hcpos
    have hsplit : Real.logb l H = Real.logb l c + Real.logb l (H / c) := by
      rw [← Real.logb_mul hcpos.ne' hx.ne']
      congr 1; field_simp
    have hlogc : Real.logb l c ≤ (j:ℝ) + 1 := by
      rw [hc, Real.logb_pow]
      have h1 : Real.logb l ((l:ℝ)-1) ≤ 1 := by
        calc Real.logb l ((l:ℝ)-1) ≤ Real.logb l l :=
              Real.logb_le_logb_of_le (by linarith) (by linarith) (by linarith)
          _ = 1 := Real.logb_self_eq_one (by linarith)
      push_cast
      have : (0:ℝ) ≤ (j:ℝ) + 1 := by positivity
      nlinarith
    have hlx : Real.logb l (H / c) ≤ H / c := by
      unfold Real.logb
      have hle := Real.log_le_sub_one_of_pos hx
      rcases le_or_gt (Real.log (H / c)) 0 with hn | hp
      · have : Real.log (H / c) / Real.log l ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hn (by linarith)
        linarith
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
    rw [hsplit]; linarith
