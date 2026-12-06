-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.foldT_rev
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:29:19.722921+00:00
-- url     : https://prove2.me/submissions/e8c98928-2a3c-4d06-9a7a-80fcf180ae95

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_ff.hex_40.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_foldT_comm
import Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_Tc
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
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (s : ℂ) : ∀ (L : List C.Letter) {f : Mx k r → E},
    SmoothLev k r 0 Set.univ f → ∀ g ∈ Glev k r 0 ∩ Set.univ, foldT k r s L.reverse f g = foldT k r s L f g
  | [], _, _, _, _ => rfl
  | a :: L, f, hf, g, hg => by
    have e : foldT k r s (a :: L).reverse f = foldT k r s L.reverse (Tc k r s (a.2 : ℂ) f) := by
      simp [foldT, List.reverse_cons, List.foldr_append]
    rw [e, solution s L ((good_Tc s (a.2 : ℂ)).sm f hf) g hg, foldT_comm s a L hf g hg]
    rfl
