-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocalTestVectors.continuous_diagGL2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:53:05.144892+00:00
-- url     : https://prove2.me/submissions/f17b4cca-1d06-4d76-9895-eafbe25351b5

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
theorem solution :
    Continuous (fun p : Fˣ × Fˣ => (dg2 p.1 p.2 : GL (Fin 2) F)) := by 
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [dg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
    · exact Units.continuous_val.comp continuous_fst
    · exact continuous_const
    · exact continuous_const
    · exact Units.continuous_val.comp continuous_snd
  · fin_cases i <;> fin_cases j <;>
      simp only [dg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
    · exact Units.continuous_val.comp (continuous_inv.comp continuous_fst)
    · exact continuous_const
    · exact continuous_const
    · exact Units.continuous_val.comp (continuous_inv.comp continuous_snd)
