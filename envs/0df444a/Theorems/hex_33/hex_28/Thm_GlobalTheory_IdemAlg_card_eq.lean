-- Prove2me | Theorems.hex_33.hex_28.Thm_GlobalTheory_IdemAlg_card_eq
-- name    : GlobalTheory.IdemAlg.card_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:05:18.668644+00:00
-- url     : https://prove2.me/theorems/332860c7-70dd-59c9-85c1-675230c2758c
-- title:
--   Idem Alg: card eq
-- statement:
--   The Idem Alg construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentOfComm.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentOfComm.lean#L17-L22

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulCoeffMemStatement
import Definitions.hex_d9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IdemAlg
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.IdemAlg.card_eq : D.what₂.restRowsFiniteGroupCard = Nat.card (G0g N) := by sorry
