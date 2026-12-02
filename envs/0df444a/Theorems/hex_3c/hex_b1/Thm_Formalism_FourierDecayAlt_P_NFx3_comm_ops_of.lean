-- Prove2me | Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P_NFx3_comm_ops_of
-- name    : Formalism.FourierDecayAlt.P.NFx3.comm_ops_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:24.503327+00:00
-- url     : https://prove2.me/theorems/3cb1fbe8-73d3-5dff-9518-5de4265b0087
-- title:
--   NFx3: comm ops of
-- statement:
--   The NFx3 construction uses the comm ops of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L691-L721
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L691-L721

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.comm_ops_of (X : ActualOps k r z z' π π') (L0 : PreLevel (Q.Pr (RadSp k r z z' π π')) r)
    (hL0 : IsActualPre X L0) {x y : Module.End ℂ (RadSp k r z z' π π')}
    (hx1 : ∀ l i, Commute x (X.op l i)) (hy1 : ∀ l i, Commute y (X.op l i)) :
    (∀ g ∈ L0.crdOps, Commute (Q.mkP x y) g) ∧
      ((∀ j, Commute x (X.fn j)) → (∀ j, Commute y (X.fn j)) → ∀ g ∈ L0.ops, Commute (Q.mkP x y) g) := by sorry
