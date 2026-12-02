-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.rht0_zero_zero_apply_e1_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:02:00.298+00:00
-- url     : https://prove2.me/submissions/dc83237e-f06a-4fbc-b4ef-88e6e7e4de96

import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution (b : S) {d : ℂ} (hd : d ≠ 1) (x : Wd.Ix S) :
    (Wd.Rht0 b d : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) 0 0 x Wd.e1 = if x = Wd.e1 then 1 else 0  := by
  have hcond : (x b = 0 ∧ (Wd.e1 : Wd.Ix S) b = 0 ∧ ∀ c, c ≠ b → x c = Wd.e1 c) ↔ x = Wd.e1 := by
    constructor
    · rintro ⟨h1, _, h3⟩
      funext c
      by_cases hc : c = b
      · subst hc; simpa [Wd.e1] using h1
      · exact h3 c hc
    · rintro rfl; simp [Wd.e1]
  have hd1 : d - 1 ≠ 0 := sub_ne_zero.2 hd
  simp only [Wd.Rht0, Wd.Q0, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq]
  simp only [Wd.eU, Matrix.of_apply, Matrix.one_apply, hcond]
  by_cases hx : x = Wd.e1
  · simp [hx]; field_simp
  · simp [hx]

