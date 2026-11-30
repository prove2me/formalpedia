-- Prove2me | Theorems.hex_28.hex_d7.Thm_GlobalTheory_FockDegree_smul_I_Jm_mem
-- name    : GlobalTheory.FockDegree.smul_I_Jm_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:36:38.820293+00:00
-- url     : https://prove2.me/theorems/28d749be-b793-5f85-a47e-8f096d16b5a7
-- title:
--   Fock Degree: smul I Jm mem
-- statement:
--   The Fock Degree construction uses the smul I Jm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L50-L56

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg

theorem GlobalTheory.FockDegree.smul_I_Jm_mem (p q : ℕ) (t : ℝ) : t • (Complex.I • Jm p q) ∈ upq p q := by sorry
