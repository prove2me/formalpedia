-- Prove2me | Theorems.hex_08.hex_d9.Thm_GlobalTheory_EtaleCompletionLift_formallyUnramified_quotient
-- name    : GlobalTheory.EtaleCompletionLift.formallyUnramified_quotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:50.729017+00:00
-- url     : https://prove2.me/theorems/08d9d47f-1686-5fc0-bce2-a0e7b60f890b
-- title:
--   Etale Completion Lift: formally Unramified quotient
-- statement:
--   The Etale Completion Lift construction uses the formally Unramified quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L29-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L29-L62

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
variable {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra O S]
omit [IsNoetherianRing O]

theorem GlobalTheory.EtaleCompletionLift.formallyUnramified_quotient (hm : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S)
    [Module.Finite O (S ⧸ maximalIdeal S)] [Algebra.FormallyUnramified O (S ⧸ maximalIdeal S)] (n : ℕ) :
    Algebra.FormallyUnramified O (S ⧸ (maximalIdeal O ^ (n + 1)).map (algebraMap O S)) := by sorry
