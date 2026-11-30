-- Prove2me | solution 1 for GlobalTheory.T.exists_algebraicNumber_congr_mod_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:28.274106+00:00
-- url     : https://prove2.me/submissions/092fa705-2b9b-460a-90aa-71aadd058297

import Mathlib
import Definitions.hex_2c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgebraicNumberCongrModPrimePow
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_cd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgebraicNumberCongrModPrimePowStatement
import Theorems.hex_dc.hex_3a.Thm_GlobalTheory_K5_DenseAlg_exists_mem_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (A : ValuationSubring Ω) (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, (∀ x, x ∈ A ↔ IsInt p (j x)) → ∀ (k : ℕ) (e : Ωl), IsInt p e → IsAlgZp p e → ∃ a ∈ A, Cong p k e (j a) := by
  first | exact @GlobalTheory.K5.DenseAlg.exists_mem_cong | exact GlobalTheory.K5.DenseAlg.exists_mem_cong | (intros; apply GlobalTheory.K5.DenseAlg.exists_mem_cong <;> assumption)
end _root_.GlobalTheory.T
