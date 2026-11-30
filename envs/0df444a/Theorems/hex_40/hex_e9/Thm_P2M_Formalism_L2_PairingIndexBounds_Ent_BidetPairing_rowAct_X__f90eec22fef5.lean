-- Prove2me | Theorems.hex_40.hex_e9.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rowAct_X__f90eec22fef5
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rowAct_X__f90eec22fef5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:27:06.862268+00:00
-- url     : https://prove2.me/theorems/40e970a9-e85e-42bd-8209-74bc1437cd8a
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing row Act X  f90eec22fef5: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing row Act X  f90eec22fef5
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing row Act X  f90eec22fef5 construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing row Act X  f90eec22fef5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L137-L140

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rowAct_X__f90eec22fef5 {R : Type*} [CommRing R] {r n : ℕ} (g : Matrix (Fin r) (Fin r) R) (v : Fin r × Fin n) :
    rowAct R g (X v) = ∑ b : Fin r, C (g v.1 b) * X (b, v.2) := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«rowAct_X'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rowAct_X__f90eec22fef5
