-- Prove2me | Theorems.hex_08.hex_b6.Thm_GlobalTheory_Parabolic_conj_mem_blockTri
-- name    : GlobalTheory.Parabolic.conj_mem_blockTri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:07:13.213317+00:00
-- url     : https://prove2.me/theorems/08b6cb13-fd37-5169-a810-218487af26c1
-- title:
--   Parabolic: conj mem block Tri
-- statement:
--   The Parabolic construction uses the conj mem block Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L182-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L182-L184

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV GlobalTheory.FiniteGL GlobalTheory.PRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.Parabolic
variable {k : Type} [Field k] {N : ℕ}

theorem GlobalTheory.Parabolic.conj_mem_blockTri {b : Fin N → ℕ} {w : Equiv.Perm (Fin N)} {g : GL (Fin N) k} :
    permGL k w * g * (permGL k w)⁻¹ ∈ blockTri b ↔ g ∈ blockTri (b ∘ w) := by sorry
