-- Prove2me | solution 1 for GlobalTheory.WachPlace.colL_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:45:33.763481+00:00
-- url     : https://prove2.me/submissions/b37f75a9-07ad-4a77-a8c9-fe98f5d369b2

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
import Theorems.hex_c2.hex_9a.Thm_GlobalTheory_WachPlace_linL_vecL
import Theorems.hex_9a.hex_0a.Thm_GlobalTheory_WachPlace_linL_mul
import Theorems.hex_ad.hex_49.Thm_GlobalTheory_WachPlace_colL_mul_le
import Theorems.hex_3e.hex_15.Thm_GlobalTheory_WachPlace_ker_eq_colL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}
namespace GlobalTheory.WachPlace
theorem _root_.solution {B : Mx F⟦X⟧ a (a + 1)} {C : Mx F⟦X⟧ 1 (a + 1)} {E : Mx F⟦X⟧ (a + 1) a} (h : C * E = 0)
    (hE : lrank E = a) (hC1 : lrank C = 1) {y : Fin (a + 1) → F⟦X⟧} {m : ℕ} (hy : C.mulVec y = fun _ => X ^ m) :
    colL B = colL (B * E) ⊔ Submodule.span (LaurentSeries F) {vecL (B.mulVec y)} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have h0 : algebraMap F⟦X⟧ (LaurentSeries F) (X ^ m) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F⟦X⟧ (LaurentSeries F))).2 (pow_ne_zero _ X_ne_zero)
    let s : LaurentSeries F := linL C z 0 / algebraMap F⟦X⟧ (LaurentSeries F) (X ^ m)
    have hk : z - s • vecL y ∈ colL E := by
      rw [← ker_eq_colL h hE hC1, LinearMap.mem_ker, map_sub, map_smul, linL_vecL, hy]
      funext j
      rw [Subsingleton.elim j 0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecL, div_mul_cancel₀ _ h0, sub_self]
      rfl
    obtain ⟨v, hv⟩ := hk
    have : linL B z = linL (B * E) v + s • vecL (B.mulVec y) := by
      rw [linL_mul, LinearMap.comp_apply, hv, map_sub, map_smul, linL_vecL, sub_add_cancel]
    rw [this]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine sup_le (colL_mul_le _ _) ?_
    rw [Submodule.span_singleton_le_iff_mem, ← linL_vecL]
    exact LinearMap.mem_range_self _ _
end GlobalTheory.WachPlace
