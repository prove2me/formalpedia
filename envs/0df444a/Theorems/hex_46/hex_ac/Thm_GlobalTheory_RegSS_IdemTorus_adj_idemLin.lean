-- Prove2me | Theorems.hex_46.hex_ac.Thm_GlobalTheory_RegSS_IdemTorus_adj_idemLin
-- name    : GlobalTheory.RegSS.IdemTorus.adj_idemLin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:04:32.165948+00:00
-- url     : https://prove2.me/theorems/46aca3a9-d516-5920-b3dc-91cebc739251
-- title:
--   Idem Torus: adj idem Lin
-- statement:
--   The Idem Torus construction uses the adj idem Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L61-L65

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]

theorem GlobalTheory.RegSS.IdemTorus.adj_idemLin (σ : A →+* A) {J : Matrix n n A} (hJ : IsUnit J.det) (p : ι → Matrix n n A)
    (c : ι → A) : adj σ J (idemLin p c) = idemLin (fun k => adj σ J (p k)) (fun k => σ (c k)) := by sorry
