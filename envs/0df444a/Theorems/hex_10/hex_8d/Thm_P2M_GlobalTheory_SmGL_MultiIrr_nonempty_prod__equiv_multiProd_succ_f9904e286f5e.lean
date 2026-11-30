-- Prove2me | Theorems.hex_10.hex_8d.Thm_P2M_GlobalTheory_SmGL_MultiIrr_nonempty_prod__equiv_multiProd_succ_f9904e286f5e
-- name    : P2M_GlobalTheory_SmGL_MultiIrr_nonempty_prod__equiv_multiProd_succ_f9904e286f5e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:14:58.597839+00:00
-- url     : https://prove2.me/theorems/108d1f23-8644-5e29-855e-fc206dd2bb44
-- title:
--   P2 M Global Theory Sm GL Multi Irr nonempty prod  equiv multi Prod succ f9904e286f5e: P2 M Global Theory Sm GL Multi Irr nonempty prod  equiv multi Prod succ f9904e286f5e
-- statement:
--   The P2 M Global Theory Sm GL Multi Irr nonempty prod  equiv multi Prod succ f9904e286f5e construction uses the P2 M Global Theory Sm GL Multi Irr nonempty prod  equiv multi Prod succ f9904e286f5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L87-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L87-L108

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {m : Fin (s + 1) → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {b n : Type} [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem P2M_GlobalTheory_SmGL_MultiIrr_nonempty_prod__equiv_multiProd_succ_f9904e286f5e (d : Fin (s + 1) → ℕ)
    (hd : ∑ i, d i = d 0 + ∑ i : Fin s, d i.succ) {X : Fin (s + 1) → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Module ℂ (X i)] (σ : ∀ i, Representation ℂ (GL (Fin (d i)) k) (X i)) :
    Nonempty ((prod₂ (σ 0) (multiProd (stdBlocks (fun i : Fin s => d i.succ) rfl)
      fun i : Fin s => σ i.succ)).Equiv (multiProd (stdBlocks d hd) σ)) := by sorry

alias «GlobalTheory».«SmGL».«MultiIrr».«nonempty_prod₂_equiv_multiProd_succ» := P2M_GlobalTheory_SmGL_MultiIrr_nonempty_prod__equiv_multiProd_succ_f9904e286f5e
