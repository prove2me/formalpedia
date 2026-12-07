-- Prove2me | Theorems.hex_46.hex_cd.Thm_GlobalTheory_MidMixedCell_isIrreducible
-- name    : GlobalTheory.MidMixedCell.isIrreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:55:54.938645+00:00
-- url     : https://prove2.me/theorems/46cd186e-3542-514c-94b2-22f98e97e3e6
-- title:
--   Mid Mixed Cell: is Irreducible
-- statement:
--   The Mid Mixed Cell construction uses the is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrreducibleAlt.lean#L12-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrreducibleAlt.lean#L12-L53

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_9b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducible
import Definitions.hex_51.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleAlt
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_LeftEndJacquet_isIrreducible
import Theorems.hex_00.hex_d8.Thm_GlobalTheory_LocGL_HasSupport_isIrreducible
import Theorems.hex_e1.hex_a8.Thm_GlobalTheory_MixedCell_isIrreducible
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_RightEnd_isIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.IndLineGL
open GlobalTheory GlobalTheory.MidMixedCell

theorem GlobalTheory.MidMixedCell.isIrreducible : GlobalTheory.Published.GeometricLemmaFiltration → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ), IsSmoothChar α₀ → IsSmoothChar β₀ →
    (∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1) → (∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) → a' < a →
    ∀ b : SizeMatrix (Two (Fin a) (Fin a')) (fun j : Fin 3 => Fin (blk3 m j)),
      b.1 false 0 ≠ b.1 false 2 → (cellMid k α₀ β₀ b.1).IsIrreducible := by sorry
