-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorExpansion.quantum_minor_expansion_first_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:14:22.876306+00:00
-- url     : https://prove2.me/submissions/6d57f67d-ba19-4c3e-9848-6179e099a0d7

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_sumA
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
variable {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ} (E : Fin (m + 2) → Fin (m + 2) → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorExpansion
theorem _root_.solution (hE : GlRel E) (q c : Fin (m + 2)) (u : ℂ) :
    ∑ p : Fin (m + 2), ((-1 : ℤ) ^ (p : ℕ)) • (qminor E q.succAbove p.succAbove u * Tm E (u + 1) c p) =
      if c = q then ((-1 : ℤ) ^ (q : ℕ)) • qdet E (u + 1) else 0 := by
  have h := sumA E hE id id q c (u + 1)
  simp only [Function.id_comp, id_eq, add_sub_cancel_right] at h
  exact h
end Formalism.FourierDecayAlt.P.QuantumMinorExpansion
