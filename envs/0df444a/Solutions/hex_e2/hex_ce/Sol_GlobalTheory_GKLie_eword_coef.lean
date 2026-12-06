-- Prove2me | solution 1 for GlobalTheory.GKLie.eword_coef
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:11.656459+00:00
-- url     : https://prove2.me/submissions/f053d4ef-ee65-439e-bb17-6bae6433f3ee

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_de.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandTraceConjInvertibleScalarMatrixStatement
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ElementaryTracePowerCyclicWordsStatement
import Definitions.hex_a6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeAlgebraLiftMonoidSumStatement
import Definitions.hex_e3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormulaStatement
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Theorems.hex_61.hex_e3.Thm_GlobalTheory_GKLie_gAct_coe
import Theorems.hex_0b.hex_a5.Thm_GlobalTheory_T_matrix_coefficient_derivative_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) (w' : H) :
    ∀ (l : List (Fin n × Fin n)) (u : kFinVec ε ρ) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      Eword ε l (fun x => ⟪w', ρ x u⟫_ℂ) g =
        ⟪w', ρ g (((l.map fun ab : Fin n × Fin n => gAct hρ hV (single ab.1 ab.2 1)).prod u : kFinVec ε ρ) : H)⟫_ℂ := by
  intro l
  induction l with
  | nil => intro u g _; simp [Formalism.REAL.Eword]
  | cons p l ih =>
    intro u g hg
    rw [Formalism.REAL.Eword.eq_2]
    beta_reduce
    rw [GlobalTheory.T.matrix_coefficient_derivative_formula n ε H ρ hρ _ (hV.smooth _ ((l.map fun ab : Fin n × Fin n =>
      gAct hρ hV (single ab.1 ab.2 1)).prod u).2) w' _ (fun g' hg' => ih u g' hg') p.1 p.2 g hg]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, gAct_coe]
