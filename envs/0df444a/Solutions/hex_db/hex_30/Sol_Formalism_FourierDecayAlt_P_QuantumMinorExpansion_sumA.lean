-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorExpansion.sumA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:57.783059+00:00
-- url     : https://prove2.me/submissions/c7e1c281-ab22-4e3e-87ca-8949fe1e7a3d

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_ed.hex_44.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_cons_row
import Theorems.hex_fe.hex_2a.Thm_Formalism_FourierDecayAlt_P_Qx6_quantum_minor_expand_last_line
import Theorems.hex_b3.hex_97.Thm_Formalism_FourierDecayAlt_P_expansion_last_line
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorExpansion
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.Qx6
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorExpansion
theorem _root_.solution (hE : GlRel E) {N : ℕ} (a b : Fin (N + 1) → Fin n) (q c : Fin (N + 1)) (w : ℂ) :
    ∑ x : Fin (N + 1), ((-1 : ℤ) ^ (x : ℕ)) •
        (qminor E (a ∘ q.succAbove) (b ∘ x.succAbove) (w - 1) * Tm E w (a c) (b x)) =
      if c = q then ((-1 : ℤ) ^ (q : ℕ)) • qminor E a b w else 0 := by
  rw [← cons_row, quantum_minor_expand_last_line E expansion_last_line quantumMinorRowSkew_holds hE]
end Formalism.FourierDecayAlt.P.QuantumMinorExpansion
