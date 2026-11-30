-- Prove2me | Theorems.hex_47.hex_5b.Thm_GlobalTheory_KZ_Transport_mapF_sub
-- name    : GlobalTheory.KZ.Transport.mapF_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:58.895812+00:00
-- url     : https://prove2.me/theorems/475b592c-d6e4-4a24-823c-cddff347ea5c
-- title:
--   Transport: map F sub
-- statement:
--   The Transport construction uses the map F sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L31-L32

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Transport
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.KZ.Transport.mapF_sub (φ : R →+* S) (F G : ℂ → MvPolynomial (Fin 2) R) : mapF φ (F - G) = mapF φ F - mapF φ G := by sorry
