-- Prove2me | Theorems.hex_37.hex_01.Thm_GlobalTheory_Ord2_cg_of_le
-- name    : GlobalTheory.Ord2.cg_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:44:30.971408+00:00
-- url     : https://prove2.me/theorems/370124b3-57e1-5e1d-b0fe-b236a4448fef
-- title:
--   Ord2: cg of le
-- statement:
--   The Ord2 construction uses the cg of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L45-L52

import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.cg_of_le {a : ℕ → Qbar l} (h : ∀ n, Cg n (a (n + 1)) (a n)) {n m : ℕ} (hnm : n ≤ m) :
    Cg n (a m) (a n) := by sorry
