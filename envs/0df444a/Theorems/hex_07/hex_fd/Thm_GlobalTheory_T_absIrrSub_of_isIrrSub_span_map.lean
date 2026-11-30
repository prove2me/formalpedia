-- Prove2me | Theorems.hex_07.hex_fd.Thm_GlobalTheory_T_absIrrSub_of_isIrrSub_span_map
-- name    : GlobalTheory.T.absIrrSub_of_isIrrSub_span_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:13.310325+00:00
-- url     : https://prove2.me/theorems/07fde56e-8cad-5710-a437-b162cc4c2ded
-- title:
--   T: abs Irr Sub of is Irr Sub span map
-- statement:
--   The T construction uses the abs Irr Sub of is Irr Sub span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMap
import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absIrrSub_of_isIrrSub_span_map : ∀ {k Γ L : Type} [Field k] [Group Γ] [Field L] [IsAlgClosed L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k)), IsInv ρ W → IsIrrSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W : Set (Fin a → k)))) → AbsIrrSub ρ W := by sorry
