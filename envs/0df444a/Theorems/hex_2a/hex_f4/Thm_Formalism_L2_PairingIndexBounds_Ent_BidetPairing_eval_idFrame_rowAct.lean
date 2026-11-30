-- Prove2me | Theorems.hex_2a.hex_f4.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_eval_idFrame_rowAct
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.eval_idFrame_rowAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:23.684059+00:00
-- url     : https://prove2.me/theorems/2af4f734-acb8-5929-bdca-354e13d31088
-- title:
--   Bidet Pairing: eval id Frame row Act
-- statement:
--   The Bidet Pairing construction uses the eval id Frame row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L151-L163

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.eval_idFrame_rowAct {R : Type*} [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (F : MvPolynomial (Fin n × Fin n) R) :
    eval (idFrame R n n) (rowAct R g F) = eval (fun v => g v.1 v.2) F := by sorry
