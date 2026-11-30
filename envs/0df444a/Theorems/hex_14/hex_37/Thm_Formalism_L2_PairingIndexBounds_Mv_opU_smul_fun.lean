-- Prove2me | Theorems.hex_14.hex_37.Thm_Formalism_L2_PairingIndexBounds_Mv_opU_smul_fun
-- name    : Formalism.L2.PairingIndexBounds.Mv.opU_smul_fun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:39.072911+00:00
-- url     : https://prove2.me/theorems/1437fac6-2a5f-4030-8e1b-f049c13b6aaf
-- title:
--   Mv: op U smul fun
-- statement:
--   The Mv construction uses the op U smul fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L20-L22

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.opU_smul_fun (H : Sesq V) (x : V) (r : ℂ) (F : V → ℂ) (z : V) :
    opU H x (fun v => r * F v) z = r * opU H x F z := by sorry
