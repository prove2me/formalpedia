-- Prove2me | solution 2 for Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding.mem_decomposition_subgroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:51.713088+00:00
-- url     : https://prove2.me/submissions/c5834204-55b1-4aeb-b168-45962fe7cb35

import Mathlib
import Definitions.hex_3c.hex_86.Def_Formalism_TameInertiaTowers_StatementGroup
import Definitions.hex_11.hex_d1.Def_Formalism_TameInertiaTowers_CentralOrderTwo_MemDecompositionSubgroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Subgroup
open Formalism Formalism.TwoAdicCyclotomicDecomposition
open Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding
theorem solution {n : ℕ} {g : GalL n} : g ∈ D2 n ↔ g.2.2 = 1 := by 
  exact Iff.rfl
