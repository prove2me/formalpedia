-- Prove2me | Theorems.hex_1f.hex_2e.Thm_UpperTheory_TNZ_ParabolicMaximalCompact_leviProj_mem_KO
-- name    : UpperTheory.TNZ.ParabolicMaximalCompact.leviProj_mem_KO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:52:04.926151+00:00
-- url     : https://prove2.me/theorems/1f2ec195-ff42-46d6-87a1-6d113a1e9723
-- title:
--   Parabolic Maximal Compact: levi Proj mem KO
-- statement:
--   The Parabolic Maximal Compact construction uses the levi Proj mem KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ParabolicMaximalCompact.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ParabolicMaximalCompact.lean#L15-L27

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_d4.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ParabolicMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.ParabolicMaximalCompact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.ParabolicMaximalCompact.leviProj_mem_KO {s n : ℕ} (d : Fin s → ℕ) (hd : ∑ a, d a = n) (p : parab k (stdBlocks d hd))
    (hp : (p : GL (Fin n) k) ∈ KO k (Fin n)) (a : Fin s) :
    leviProj k (stdBlocks d hd) p a ∈ KO k (Fin (d a)) := by sorry
