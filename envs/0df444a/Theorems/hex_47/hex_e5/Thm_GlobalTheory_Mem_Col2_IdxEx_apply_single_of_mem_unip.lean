-- Prove2me | Theorems.hex_47.hex_e5.Thm_GlobalTheory_Mem_Col2_IdxEx_apply_single_of_mem_unip
-- name    : GlobalTheory.Mem.Col2.IdxEx.apply_single_of_mem_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:32.817798+00:00
-- url     : https://prove2.me/theorems/47e50f74-33b4-5922-be0a-9a0e0bbe8f26
-- title:
--   Idx Ex: apply single of mem unip
-- statement:
--   The Idx Ex construction uses the apply single of mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneDetEqOne.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneDetEqOne.lean#L8-L29

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_cc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx

theorem GlobalTheory.Mem.Col2.IdxEx.apply_single_of_mem_unip {F : Type} [Field F] {n c : ℕ} {r : (Fin (n + c) → F) ≃ₗ[F] (Fin (n + c) → F)}
    (hr : r ∈ Loc.N1 F n c) (s l : Fin (n + c)) (hl : s ≤ l) :
    r (Pi.single s 1) l = (Pi.single s 1 : Fin (n + c) → F) l := by sorry
