-- Prove2me | solution 1 for GlobalTheory.ExtCharCont.continuousAt_extChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:28.675568+00:00
-- url     : https://prove2.me/submissions/85f79482-12ba-4a6f-b73d-e29b74f613b4

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Theorems.hex_ec.hex_d9.Thm_GlobalTheory_ExtCharCont_continuousAt_locRoot
import Theorems.hex_c3.hex_9a.Thm_GlobalTheory_ExtCharCont_continuousAt_locPart
import Theorems.hex_a2.hex_b9.Thm_GlobalTheory_ExtCharCont_scalarMul_loc
import Theorems.hex_b2.hex_30.Thm_GlobalTheory_ExtCharCont_isRegSS_unitScalar_mul
import Theorems.hex_89.hex_12.Thm_GlobalTheory_ExtCharCont_continuousAt_avgChar
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_5c.hex_df.Thm_GlobalTheory_ExtChar_extChar_scalarMul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)
variable [NeZero n]
namespace GlobalTheory.ExtCharCont
theorem _root_.solution : ∀ (n : ℕ) [NeZero n] (ε : Fin n → Bool) (m : ℤ) (Θ' : SUJ ε → ℂ), (∀ g : SUJ ε, IsRegSS (suMat ε g) → ContinuousAt Θ' g) → ∀ s : UJ ε, IsRegSS (ujMat ε s) → ContinuousAt (GlobalTheory.ExtChar.extChar ε m Θ') s := by
  intro n _ ε m Θ' hΘ s hs
  have e : extChar ε m Θ' = fun y => ((locRoot ε s y : Circle) : ℂ) ^ m * avgChar ε m Θ' (locPart ε s y) := by
    funext y
    rw [← extChar_scalarMul, scalarMul_loc]
  rw [e]
  have h1 : ContinuousAt (fun y => ((locRoot ε s y : Circle) : ℂ)) s :=
    continuous_subtype_val.continuousAt.comp (continuousAt_locRoot ε s)
  refine (h1.zpow₀ m (Or.inl (Circle.coe_ne_zero _))).mul ?_
  exact ContinuousAt.comp (f := locPart ε s)
    (continuousAt_avgChar ε m Θ' hΘ _ (isRegSS_unitScalar_mul ε (locRoot ε s s)⁻¹ s hs))
    (continuousAt_locPart ε s)
end GlobalTheory.ExtCharCont
