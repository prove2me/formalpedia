-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.z0_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:16:03.796738+00:00
-- url     : https://prove2.me/submissions/41f573de-9af2-4bd0-944b-ea2306ecbf35

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_40.hex_77.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_sum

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
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → Op X) (h : ∀ i ∈ s, Z0 (f i)) : Z0 (∑ i ∈ s, f i) := by
  unfold Z0
  rw [ap_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi
end Formalism.FourierDecayAlt.P.Dx1.LZ
