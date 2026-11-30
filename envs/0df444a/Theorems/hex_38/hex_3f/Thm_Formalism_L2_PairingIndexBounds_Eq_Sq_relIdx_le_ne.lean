-- Prove2me | Theorems.hex_38.hex_3f.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_relIdx_le_ne
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.relIdx_le_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:19.662039+00:00
-- url     : https://prove2.me/theorems/383f2444-ee5c-5ea6-a2f4-d9efebd79af8
-- title:
--   Sq: rel Idx le ne
-- statement:
--   The Sq construction uses the rel Idx le ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L114-L118

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.relIdx_le_ne {Λ Λ' P : AddSubgroup V} (h : relIdx Λ Λ' ≠ 0) (hle : P ≤ Λ') : relIdx Λ P ≠ 0 := by sorry
