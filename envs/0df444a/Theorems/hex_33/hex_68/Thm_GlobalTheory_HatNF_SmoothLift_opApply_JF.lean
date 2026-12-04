-- Prove2me | Theorems.hex_33.hex_68.Thm_GlobalTheory_HatNF_SmoothLift_opApply_JF
-- name    : GlobalTheory.HatNF.SmoothLift.opApply_JF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:17:52.165654+00:00
-- url     : https://prove2.me/theorems/336865c9-4e0b-5ce5-802e-5a0042843e15
-- title:
--   Smooth Lift: op Apply JF
-- statement:
--   The Smooth Lift construction uses the op Apply JF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftOfSmoothComm.lean#L16-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftOfSmoothComm.lean#L16-L68

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_13.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftOfSmoothComm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.SmoothLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF MeasureTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem GlobalTheory.HatNF.SmoothLift.opApply_JF (D : B.RealPlaceData k r Wp Wq) (A : ℝ) (m : ℕ) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (Θ : B.DiffOp k r Wp Wq) (ho : B.opOrder Θ ≤ m) (hT : TransportedAlt k r A m) (hF : B.InCC A m F)
    (g : B.Mat k r) (hg : g ∈ Om k r D.z D.z')
    (hC : ∀ p, D.inSS p → opApply Θ (rho D p F) g = rho D p (opApply Θ F) g) :
    B.opApply Θ (B.JF D F) g = B.JF D (B.opApply Θ F) g := by sorry
