-- Prove2me | solution 1 for GlobalTheory.T.ideles_finite_class_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:25.999888+00:00
-- url     : https://prove2.me/submissions/9e4a3ddc-4707-4dc9-addd-71f847e43f06

import Mathlib
import Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_f3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecompositionStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_23.hex_81.Thm_GlobalTheory_ClassCover_exists_finset_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L],
    ∃ S : Finset (AfE ℚ L)ˣ, ∀ x : (AfE ℚ L)ˣ, ∃ s ∈ S, ∃ a : Lˣ, ∃ k ∈ intU ℚ L, x = s * ratId ℚ L a * k := by
  first | exact @GlobalTheory.ClassCover.exists_finset_cover | exact GlobalTheory.ClassCover.exists_finset_cover | (intros; apply GlobalTheory.ClassCover.exists_finset_cover <;> assumption)
end _root_.GlobalTheory.T
