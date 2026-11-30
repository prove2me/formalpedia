-- Prove2me | Theorems.hex_43.hex_2a.Thm_GlobalTheory_Mem_Chr_tameLoc_loc
-- name    : GlobalTheory.Mem.Chr.tameLoc_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:50:55.585832+00:00
-- url     : https://prove2.me/theorems/432a527e-2a66-59a8-9b46-427132759e06
-- title:
--   Chr: tame Loc loc
-- statement:
--   The Chr construction uses the tame Loc loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L193-L195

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
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.tameLoc_loc {χ : HChar L} (hu : χ.IsUnitary) {v : HeightOneSpectrum (𝓞 L)} (ht : χ.TameAt v) :
    TameLoc v (χ.loc v) := by sorry
