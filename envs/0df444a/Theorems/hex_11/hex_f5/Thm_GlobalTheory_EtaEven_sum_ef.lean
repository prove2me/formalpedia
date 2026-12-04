-- Prove2me | Theorems.hex_11.hex_f5.Thm_GlobalTheory_EtaEven_sum_ef
-- name    : GlobalTheory.EtaEven.sum_ef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:56.187483+00:00
-- url     : https://prove2.me/theorems/11f5c60c-68ac-5cd3-9bc0-4c90754a1a47
-- title:
--   Eta Even: sum ef
-- statement:
--   The Eta Even construction uses the sum ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableCpowDiscr.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableCpowDiscr.lean#L18-L31

import Mathlib
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_d6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeRatioPosOfPublished
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.HeckeOne Filter Topology
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open GroundTheory.Global Complex
open GlobalTheory GlobalTheory.EtaEven
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EtaEven.sum_ef (v : HeightOneSpectrum (𝓞 F)) :
    ∑ w ∈ aboveF (L := E) F v, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) =
      Module.finrank F E := by sorry
