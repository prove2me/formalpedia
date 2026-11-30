-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.psi_mul_nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:00:39.996712+00:00
-- url     : https://prove2.me/submissions/01f2d0d1-af9c-489d-b7a1-02f90bdc18dc

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_5f.hex_ca.Thm_Formalism_QuantumDeterminants_length_additive_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (c : ℂ) {g h : B.Mat k r}
    (hg : g ∈ QuantumDeterminants.Nset k r) (hh : h ∈ QuantumDeterminants.Nset k r) : psi k r z c (g * h) = psi k r z c g * psi k r z c h := by
  unfold psi
  rw [Formalism.QuantumDeterminants.length_additive_holds k r z hz g hg h hh, mul_add, Complex.add_re, Complex.ofReal_add, mul_add,
    Complex.exp_add]
end Formalism.FourierDecayAlt.P.PBG
