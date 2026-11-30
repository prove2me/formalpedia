-- Prove2me | Theorems.hex_22.hex_71.Thm_ZFC_subset_iff
-- name    : ZFC.subset_iff
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T12:48:16.354381+00:00
-- url     : https://prove2.me/theorems/22715821-d06a-591d-93db-05d741138ae4
-- title:
--   Subset criterion for the quotient
-- statement:
--   Two pre-sets represent ZFC sets with the first contained in the second if and only if the first pre-set is a sub-pre-set of the second: for pre-sets $x$ and $y$, $\mathrm{mk}\,x \subseteq \mathrm{mk}\,y \leftrightarrow x \subseteq y$. This is the key lemma showing that the subset relation on the quotient $\mathsf{ZFC}$ is inherited from pre-sets.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L217

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem subset_iff {x y : PSet} : mk x ⊆ mk y ↔ x ⊆ y := by sorry

end ZFC
