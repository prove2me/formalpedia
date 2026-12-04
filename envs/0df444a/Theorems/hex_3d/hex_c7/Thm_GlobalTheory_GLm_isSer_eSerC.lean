-- Prove2me | Theorems.hex_3d.hex_c7.Thm_GlobalTheory_GLm_isSer_eSerC
-- name    : GlobalTheory.GLm.isSer_eSerC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:07:32.686273+00:00
-- url     : https://prove2.me/theorems/3dc79004-1340-51f8-804f-31647564f783
-- title:
--   GLm: is Ser e Ser C
-- statement:
--   The GLm construction uses the is Ser e Ser C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZOfCoeffMem.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZOfCoeffMem.lean#L29-L45

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraSeriesCentralIdempotentNeZeroStatement
import Definitions.hex_4a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoinStatement
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm

theorem GlobalTheory.GLm.isSer_eSerC (g : ℕ) [Fact g.Prime] (L : LabelDatum g) (hg : 5 ≤ g) (hG : Green) (r N : ℕ) (hN : 0 < N)
    (hd : Nat.card (GL (Fin r) (ZMod g)) ∣ N) : GlobalTheory.MemN.IsSer r g N (eSerC L r) := by sorry
