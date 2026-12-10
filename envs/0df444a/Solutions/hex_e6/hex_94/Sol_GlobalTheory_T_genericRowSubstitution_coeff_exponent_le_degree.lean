-- Prove2me | solution 1 for GlobalTheory.T.genericRowSubstitution_coeff_exponent_le_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:48:30.455954+00:00
-- url     : https://prove2.me/submissions/49044886-f294-4459-aead-32f9860bcdde

import Mathlib
import Definitions.hex_4b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegree
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegreeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_21.hex_39.Thm_GlobalTheory_GenSubDeg_genSub_coeff_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (N : ℕ) (D : ℕ) (f : MvPolynomial (Fin N × Fin N) O), f.totalDegree ≤ D → ∀ m, (GlobalTheory.HighWt.genSub O N f).coeff m ≠ 0 → ∀ v, m v ≤ D := by
  first | exact @GlobalTheory.GenSubDeg.genSub_coeff_le | exact GlobalTheory.GenSubDeg.genSub_coeff_le | (intros; apply GlobalTheory.GenSubDeg.genSub_coeff_le <;> assumption)
end _root_.GlobalTheory.T
