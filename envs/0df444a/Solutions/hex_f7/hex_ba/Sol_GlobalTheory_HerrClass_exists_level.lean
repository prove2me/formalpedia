-- Prove2me | solution 1 for GlobalTheory.HerrClass.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:52:19.98883+00:00
-- url     : https://prove2.me/submissions/fe8a2f7e-54b0-47d2-a7f1-5881b3ba0e24

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_cf.hex_88.Thm_GlobalTheory_Cyc_IsCyc_norm_eq_one
import Theorems.hex_f8.hex_8f.Thm_GlobalTheory_Cyc_IsCyc_norm_le_one
import Theorems.hex_8b.hex_12.Thm_GlobalTheory_Cyc_IsCyc_norm_sub_one_le_of_prim
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution {χ : GQ l →* ℚ_[l]ˣ} (hχ : IsCyc χ) (K : FinExt l)
    (hi : l = 2 → ∃ i : ↥K.1, i ^ 2 = -1) :
    ∃ j₀ N : ℕ, Lev l j₀ ∧ ¬ l ∣ N ∧ (l = 2 → N = 1) ∧
      ∀ g ∈ GK K, ‖(χ g : ℚ_[l]) ^ N - 1‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ)) := by
  have hl : l.Prime := Fact.out
  by_cases h2 : l = 2
  · obtain ⟨i, hi⟩ := hi h2
    refine ⟨2, 1, ⟨by norm_num, fun _ => le_rfl⟩, hl.not_dvd_one, fun _ => rfl, fun g hg => ?_⟩
    have hi' : (i : Om l) ^ 2 = -1 := by exact_mod_cast congrArg Subtype.val hi
    have hp : IsPrimitiveRoot (i : Om l) (l ^ 2) := by
      have h3 : ¬ (i : Om l) ^ l ^ 1 = 1 := by
        rw [pow_one, show (i : Om l) ^ l = (i : Om l) ^ 2 by rw [← h2], hi']
        norm_num
      have h4 : (i : Om l) ^ l ^ (1 + 1) = 1 := by
        rw [show l ^ (1 + 1) = 2 * 2 by rw [h2]; norm_num, pow_mul, hi']
        norm_num
      rw [show l ^ 2 = l ^ (1 + 1) from rfl, ← orderOf_eq_prime_pow h3 h4]
      exact IsPrimitiveRoot.orderOf _
    rw [pow_one]
    exact hχ.norm_sub_one_le_of_prim g 2 hp (hg i)
  · refine ⟨1, l - 1, ⟨le_rfl, fun e => absurd e h2⟩, ?_, fun e => absurd e h2, fun g _ => ?_⟩
    · have := hl.two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · let u : ℤ_[l] := ⟨(χ g : ℚ_[l]), hχ.norm_le_one g⟩
      have hu : IsUnit u := PadicInt.isUnit_iff.2 (hχ.norm_eq_one g)
      have h3 : PadicInt.toZMod (u ^ (l - 1) - 1) = 0 := by
        rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one (hu.map _).ne_zero, sub_self]
      have h4 : u ^ (l - 1) - 1 ∈ Ideal.span {(l : ℤ_[l]) ^ 1} := by
        rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        exact h3
      have h5 := (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).2 h4
      rw [PadicInt.norm_def] at h5
      exact h5
end GlobalTheory.HerrClass
