-- Prove2me | solution 1 for GlobalTheory.K5.DenseAlg.exists_mem_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:10:06.663469+00:00
-- url     : https://prove2.me/submissions/66cb452a-3346-468c-9389-edfefa1f2a27

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_01.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicElementApproximation
import Definitions.hex_2c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgebraicNumberCongrModPrimePow
import Theorems.hex_9a.hex_95.Thm_GlobalTheory_K5_Dense_exists_cong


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
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DenseAlg
namespace GlobalTheory.K5.DenseAlg
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime]
    (A : ValuationSubring Ω) (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl,
    (∀ x, x ∈ A ↔ IsInt p (j x)) → ∀ (k : ℕ) (e : Ωl), IsInt p e → IsAlgZp p e → ∃ a ∈ A, Cong p k e (j a) := by
  intro Ω _ _ _ p _ A Ωl _ _ hclo j hA k e he halg
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨a, ha, hc⟩ := GlobalTheory.K5.Dense.exists_cong p Ωl hclo Ω j k e he halg
  exact ⟨a, (hA a).2 ha, hc⟩
end GlobalTheory.K5.DenseAlg
