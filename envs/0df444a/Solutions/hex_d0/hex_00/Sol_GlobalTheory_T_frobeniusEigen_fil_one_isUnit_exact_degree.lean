-- Prove2me | solution 1 for GlobalTheory.T.frobeniusEigen_fil_one_isUnit_exact_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:09:57.129354+00:00
-- url     : https://prove2.me/submissions/c4c2c979-dc10-4cdd-a324-260ba7f55e4d

import Mathlib
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_6c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegreeStatement
import Theorems.hex_91.hex_a7.Thm_GlobalTheory_MemLoc_EigenDegree_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (C : GlobalTheory.MemLoc.Core l) (n : ℕ), 0 < n → ∀ x : Per.Bcris l, (⇑(Per.φB l))^[n] x = (l : Per.Bcris l) * x → x ≠ 0 → C.ι x ∈ Per.FilD l 1 → (∀ j : ℕ, j < n → C.ι ((⇑(Per.φB l))^[j] x) ∈ Per.FilD l 0) → IsUnit x ∧ C.ι x ∉ Per.FilD l 2 ∧ ∀ j : ℕ, 0 < j → j < n → C.ι ((⇑(Per.φB l))^[j] x) ∉ Per.FilD l 1 := by
  first | exact @GlobalTheory.MemLoc.EigenDegree.main | exact GlobalTheory.MemLoc.EigenDegree.main | (intros; apply GlobalTheory.MemLoc.EigenDegree.main <;> assumption)
