-- Prove2me | Theorems.hex_40.hex_48.Thm_GlobalTheory_HRatFrame_trace_conjTranspose_mul_self_sum
-- name    : GlobalTheory.HRatFrame.trace_conjTranspose_mul_self_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:08:20.307899+00:00
-- url     : https://prove2.me/theorems/4048c1a5-1c2d-5819-a5d3-7bdf797a5171
-- title:
--   HRat Frame: trace conj Transpose mul self sum
-- statement:
--   The HRat Frame construction uses the trace conj Transpose mul self sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHomHermitianTraceFormSelfEqFrameNormSum.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHomHermitianTraceFormSelfEqFrameNormSum.lean#L16-L20

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
import Definitions.hex_47.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSemicharacterEqNegOnePowTraceExponent
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHomHermitianTraceFormSelfEqFrameNormSum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HRatFrame

theorem GlobalTheory.HRatFrame.trace_conjTranspose_mul_self_sum {R : Type*} [CommRing R] [StarRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    Matrix.trace (Aᴴ * A) = ∑ a, ∑ b, star (A a b) * A a b := by sorry
