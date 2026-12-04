-- Prove2me | Theorems.hex_3e.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LeftTypeActionHermitianCurvature_mem_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LeftTypeActionHermitianCurvature.mem_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:05.224478+00:00
-- url     : https://prove2.me/theorems/3e878f52-0a7d-577f-b7cd-78b5e5f113f8
-- title:
--   Left Type Action Hermitian Curvature: mem left
-- statement:
--   The Left Type Action Hermitian Curvature construction uses the mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftTypeActionHolds.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftTypeActionHolds.lean#L20-L23

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_85.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeAction
import Definitions.hex_d0.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeActionHolds
import Theorems.hex_0f.hex_68.Thm_Formalism_FourierDecayAlt_P_QrD_mem_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LeftTypeActionHermitianCurvature
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wp] {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)} {D : Set (Mx k r)} {J : Mx k r → (Wq →L[ℂ] Wp)} {i : Fin (r + 1)} {mm : ℕ∞}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LeftTypeActionHermitianCurvature.mem_left (hD : IsDom k r z z' i D) {g h : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (hh : h ∈ UWset k r z) : h * g ∈ Glev k r i ∩ D := by sorry
