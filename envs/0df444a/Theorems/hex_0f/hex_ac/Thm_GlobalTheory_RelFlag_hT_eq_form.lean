-- Prove2me | Theorems.hex_0f.hex_ac.Thm_GlobalTheory_RelFlag_hT_eq_form
-- name    : GlobalTheory.RelFlag.hT_eq_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:06.308503+00:00
-- url     : https://prove2.me/theorems/0faca1da-067b-5a75-809e-cd22039bc740
-- title:
--   Rel Flag: h T eq form
-- statement:
--   The Rel Flag construction uses the h T eq form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraMapTraceEq.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraMapTraceEq.lean#L18-L19

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG LieU perpS)
open GlobalTheory GlobalTheory.RelFlag
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem GlobalTheory.RelFlag.hT_eq_form (x y : S.V) : S.hT y x = form (starRingEnd E) S.gram (co S x) (co S y) := by sorry
