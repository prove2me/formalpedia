-- Prove2me | Theorems.hex_3e.hex_32.Thm_Formalism_FourierDecayAlt_P5_Kfp_diagonal_transfer_action
-- name    : Formalism.FourierDecayAlt.P5.Kfp.diagonal_transfer_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:27:46.953272+00:00
-- url     : https://prove2.me/theorems/3e32d9eb-2909-40d7-92a4-0b430eb8f76e
-- title:
--   Kfp: diagonal transfer action
-- statement:
--   The Kfp construction uses the diagonal transfer action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagonalTransferAction.lean#L232-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagonalTransferAction.lean#L232-L252

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.Kfp.diagonal_transfer_action (X : ActualOps k r z z' π π') (hz : inWb k r z) (hz' : inWb k r z')
    (hπ'r : IsCRepOn (UWset k r z') π') (hπ'c : ContinuousOn π' (UWset k r z'))
    {c : Fin r → ℂ} {g : Mx k r} (hx : (c, g) ∈ DomR k r z z')
    (Bs : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ) (hBs : IsFrameOf k r [g⁻¹ *ᵥ z, z'] Bs)
    (Y : ℂ) (Ψ : RadSp k r z z' π π') (v : Wq) :
    (((X.fn 5 * X.t Y 1 1) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v =
      (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (qdet (EB π' Bs) (Y + ((k : ℂ) - 2) / 2) v) := by sorry
