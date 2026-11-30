-- Prove2me | Theorems.hex_3a.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_usage__d16181647f81
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_usage__d16181647f81
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:21.787801+00:00
-- url     : https://prove2.me/theorems/3a11c832-efd9-5c0c-9188-b4f839f83953
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig usage  d16181647f81: P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig usage  d16181647f81
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig usage  d16181647f81 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig usage  d16181647f81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L404-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L404-L424

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_usage__d16181647f81 {z' : Fin (2 * r + k + 1) → ℂ} (hz' : inWb k r z') (P : B.Mat k r)
    (hPV0 : ∀ i j : Fin (2 * r + k + 1), r + k < i.val → j.val ≤ r + k → P i j = 0)
    (hdet : P.det = (P.submatrix (e0 k r) (e0 k r)).det)
    (hζ : (fun p => herm (Hpk k r) (bvec (e0 k r p)) z') ᵥ* (P.submatrix (e0 k r) (e0 k r)) =
      (fun p => herm (Hpk k r) (bvec (e0 k r p)) z'))
    (M : Type) [AddCommGroup M] [Module ℂ M] (X : (Fin (r + k) → Fin (2 * r + k + 1)) → M) :
    ∑ c ∈ jSetR k r, (∑ i : Fin (k + 1), alP k r z' i * (P.submatrix c (rowsR k r i)).det) • X c =
      P.det • ∑ i : Fin (k + 1), alP k r z' i • X (rowsR k r i) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«InvEig».«usage₅» := P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_usage__d16181647f81
