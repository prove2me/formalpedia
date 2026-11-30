-- Prove2me | Theorems.hex_00.hex_fc.Thm_P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8
-- name    : P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:34.982293+00:00
-- url     : https://prove2.me/theorems/00fcd954-eafc-5929-ac29-f307efa694b0
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  pow eig 1ef2485255d8: P2 M Lateral Theory Div Db Cycle Count  pow eig 1ef2485255d8
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  pow eig 1ef2485255d8 construction uses the P2 M Lateral Theory Div Db Cycle Count  pow eig 1ef2485255d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L46-L48

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_84.hex_de.Thm_UpperTheory_Reformulated_B_Qp8_pow_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8 (y : Mat C N) (l : C) (w : Fin N → C) (h : y *ᵥ w = l • w) (m : ℕ) :
    (y ^ m) *ᵥ w = l ^ m • w := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«pow_eig» := P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8
