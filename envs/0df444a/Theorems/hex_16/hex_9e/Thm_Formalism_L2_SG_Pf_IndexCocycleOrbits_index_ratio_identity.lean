-- Prove2me | Theorems.hex_16.hex_9e.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_index_ratio_identity
-- name    : Formalism.L2.SG.Pf.IndexCocycleOrbits.index_ratio_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:51:34.002122+00:00
-- url     : https://prove2.me/theorems/169ea3a2-26dc-5895-8e91-0b7df3f3b61c
-- title:
--   Index Cocycle Orbits: index ratio identity
-- statement:
--   The Index Cocycle Orbits construction uses the index ratio identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/IdxCocycle.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/IdxCocycle.lean#L6-L27

import Mathlib
import Definitions.hex_38.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_OrbStabZ
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IndexCocycleOrbits

theorem Formalism.L2.SG.Pf.IndexCocycleOrbits.index_ratio_identity (m n aB aC cA : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (key : aB * n = m * aC) :
    ((m * cA : ℕ) : ℝ) / (aB : ℝ) = (n : ℝ) * ((cA : ℝ) / (aC : ℝ)) := by sorry
