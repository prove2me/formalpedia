-- Prove2me | Theorems.hex_45.hex_12.Thm_Formalism_L2_PairingIndexBounds_Rec_mem_lamOf_iff
-- name    : Formalism.L2.PairingIndexBounds.Rec.mem_lamOf_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:22.307785+00:00
-- url     : https://prove2.me/theorems/4512c926-c9a6-5ec4-a1e1-a9eabadc0508
-- title:
--   Rec: mem lam Of iff
-- statement:
--   The Rec construction uses the mem lam Of iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/MemLamOfIff.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/MemLamOfIff.lean#L38-L55

import Definitions.hex_8e.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable (D : D7)

theorem Formalism.L2.PairingIndexBounds.Rec.mem_lamOf_iff (cc : Ideal (𝓞 D.host.K)) (w : ℂ) :
    w ∈ lamOf D cc 1 ↔ ∃ c ∈ cc, psi D c = w := by sorry
