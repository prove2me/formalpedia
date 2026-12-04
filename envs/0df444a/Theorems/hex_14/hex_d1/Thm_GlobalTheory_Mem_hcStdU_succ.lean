-- Prove2me | Theorems.hex_14.hex_d1.Thm_GlobalTheory_Mem_hcStdU_succ
-- name    : GlobalTheory.Mem.hcStdU_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:48.163619+00:00
-- url     : https://prove2.me/theorems/14d1bea9-22cb-5b8a-b9ae-6719e4a17c5d
-- title:
--   Mem: hc Std U succ
-- statement:
--   The Mem construction uses the hc Std U succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HarishChandraParameterFormula.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HarishChandraParameterFormula.lean#L19-L24

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_1f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HarishChandraParameterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.hcStdU_succ (k Del : ℕ) (uF uL : ℤ) (c : Fin (k - 2) → Bool) (l : ℕ) (h : l < k - 2) :
    hcStdU k Del uF uL c (l + 1) =
      ((k - 2 - l : ℕ) : ℚ) * (4 * (Del : ℚ)) - 1 / 2 - (if c ⟨l, h⟩ then (Del : ℚ) else 0) := by sorry
