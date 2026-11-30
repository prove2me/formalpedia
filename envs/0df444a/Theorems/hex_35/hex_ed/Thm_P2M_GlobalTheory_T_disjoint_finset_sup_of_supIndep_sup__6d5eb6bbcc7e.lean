-- Prove2me | Theorems.hex_35.hex_ed.Thm_P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e
-- name    : P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:40.011719+00:00
-- url     : https://prove2.me/theorems/35ed7bdf-8a5b-5c31-ba43-7748e5c88944
-- title:
--   P2 M Global Theory T disjoint finset sup of sup Indep sup  6d5eb6bbcc7e: P2 M Global Theory T disjoint finset sup of sup Indep sup  6d5eb6bbcc7e
-- statement:
--   The P2 M Global Theory T disjoint finset sup of sup Indep sup  6d5eb6bbcc7e construction uses the P2 M Global Theory T disjoint finset sup of sup Indep sup  6d5eb6bbcc7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DisjointFinsetSupOfSupIndepSupStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DisjointFinsetSupOfSupIndepSupStatement.lean#L5-L6

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DisjointFinsetSupOfSupIndepSup
import Mathlib
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DisjointFinsetSupOfSupIndepSupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e : ∀ (R V ι : Type) [Ring R] [AddCommGroup V] [Module R V] (F : Finset ι) (G B : ι → Submodule R V), F.SupIndep (fun i => G i ⊔ B i) → (∀ i ∈ F, Disjoint (G i) (B i)) → Disjoint (F.sup G) (F.sup B) := by sorry

alias «GlobalTheory».«T».«disjoint_finset_sup_of_supIndep_sup'» := P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e
