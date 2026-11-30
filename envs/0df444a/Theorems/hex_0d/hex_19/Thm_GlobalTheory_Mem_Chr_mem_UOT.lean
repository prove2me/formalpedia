-- Prove2me | Theorems.hex_0d.hex_19.Thm_GlobalTheory_Mem_Chr_mem_UOT
-- name    : GlobalTheory.Mem.Chr.mem_UOT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:04:39.075058+00:00
-- url     : https://prove2.me/theorems/0d19fad9-99b6-47ff-9ad5-88bbdea94a17
-- title:
--   Chr: mem UOT
-- statement:
--   The Chr construction uses the mem UOT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L328-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L328-L329

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.Mem.Chr.mem_UOT {x : DtT H} : x ∈ UOT H ↔ ∃ a : Ideles H.E,
    (∀ v, Valued.v ((a : AdeleRing (𝓞 H.E) H.E).2 v) = 1) ∧ QuotientGroup.mk a = x := by sorry
