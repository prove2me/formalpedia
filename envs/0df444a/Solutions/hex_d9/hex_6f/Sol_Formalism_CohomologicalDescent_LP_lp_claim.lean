-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:01.608354+00:00
-- url     : https://prove2.me/submissions/21ea6bf8-ec85-4693-a1f3-32299a70f0cb

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Theorems.hex_45.hex_11.Thm_Formalism_CohomologicalDescent_LP_lp_stab_iSup
import Theorems.hex_c8.hex_58.Thm_Formalism_CohomologicalDescent_LP_lp_mem_Eig
import Theorems.hex_65.hex_78.Thm_Formalism_CohomologicalDescent_LP_lp_content_inj
import Theorems.hex_2b.hex_d2.Thm_Formalism_CohomologicalDescent_LP_lp_hw_cas
import Theorems.hex_fb.hex_e9.Thm_Formalism_CohomologicalDescent_LP_lp_Eig_stab
import Theorems.hex_ad.hex_1e.Thm_Formalism_CohomologicalDescent_LP_lp_key
import Theorems.hex_fe.hex_8d.Thm_Formalism_CohomologicalDescent_LP_lp_Eig_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
variable {n : ℕ} {D ε : ℕ → Fin q → Fin q → Module.End K N} {B : LinearMap.BilinForm K N}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution [FiniteDimensional K N] (hCR : CompleteRed) (hDom : HWDominant) (H : Tower n D ε B) (lam2 : Fin q → ℕ)
    (h0 : ∀ (v : N) (μ : Fin q → K), v ≠ 0 → IsHW (D 0) μ v → μ = fun b => (lam2 b : K)) (j : ℕ) (hj : j ≤ n) :
    (⨆ κ, ⨆ _ : PathTo lam2 j κ, Eig D j κ) = ⊤ ∧
      ∀ κ, PathTo lam2 j κ → ∀ z ∈ Eig D j κ, ∀ μ : Fin q → K, z ≠ 0 → IsHW (D j) μ z → μ = fun b => (κ j b : K) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · by_cases hanti : Antitone lam2
      · have hpath : PathTo lam2 0 (fun _ => lam2) :=
          ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => hanti⟩
        apply eq_top_iff.mpr
        refine le_trans ?_ (le_iSup₂_of_le (fun _ => lam2) hpath le_rfl)
        refine hCR K N q (D 0) B (H.form 0 (Nat.zero_le _)) ⊤ (Eig D 0 (fun _ => lam2))
          (fun a b x _ => trivial) (lp_Eig_stab H 0 0 le_rfl (Nat.zero_le _) _) ?_
        intro v _ μ hv
        by_cases hv0 : v = 0
        · rw [hv0]
          exact Submodule.zero_mem _
        · have hμ := h0 v μ hv0 hv
          rw [hμ] at hv
          obtain ⟨-, hcas⟩ := lp_hw_cas hDom (H.form 0 (Nat.zero_le _)) lam2 v hv0 hv
          rw [lp_mem_Eig]
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact hcas
      · have hbot : (⊤ : Submodule K N) ≤ ⊥ := by
          refine hCR K N q (D 0) B (H.form 0 (Nat.zero_le _)) ⊤ ⊥ (fun a b x _ => trivial)
            (fun a b x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) ?_
          intro v _ μ hv
          by_contra hne
          have hv0 : v ≠ 0 := fun h => hne (by rw [h]; exact Submodule.zero_mem _)
          apply hanti
          have hμ := h0 v μ hv0 hv
          rw [hμ] at hv
          exact (lp_hw_cas hDom (H.form 0 (Nat.zero_le _)) lam2 v hv0 hv).1
        exact eq_top_iff.mpr (le_trans hbot bot_le)
    · intro κ hκ z _ μ hz0 hzw
      rw [h0 z μ hz0 hzw, hκ.1]
  | succ j ih =>
    obtain ⟨ihtop, ihuniq⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · apply eq_top_iff.mpr
      rw [← ihtop]
      refine iSup₂_le fun κ hκ => ?_
      refine hCR K N q (D (j + 1)) B (H.form (j + 1) hj) (Eig D j κ) _
        (lp_Eig_stab H j (j + 1) (by omega) hj κ)
        (lp_stab_iSup _ fun κ' => lp_stab_iSup _ fun _ => lp_Eig_stab H (j + 1) (j + 1) le_rfl hj κ') ?_
      intro v hv μ hvw
      by_cases hv0 : v = 0
      · rw [hv0]
        exact Submodule.zero_mem _
      obtain ⟨b, hμ, hanti, hcas⟩ := lp_key hDom H j (by omega) κ (ihuniq κ hκ) v hv hv0 μ hvw
      obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → Fin q → ℕ,
          ∀ i, κ' i = if i = j + 1 then κ j + Pi.single b 1 else κ i := ⟨_, fun _ => rfl⟩
      have hκ'le : ∀ i ≤ j, κ' i = κ i := fun i hi => by rw [hκ', if_neg (by omega)]
      have hκ'top : κ' (j + 1) = κ j + Pi.single b 1 := by rw [hκ', if_pos rfl]
      have hpath : PathTo lam2 (j + 1) κ' := by
        refine ⟨by rw [hκ'le 0 (Nat.zero_le _)]; exact hκ.1, ?_, ?_⟩
        · intro i hi
          by_cases hij : i = j
          · subst hij
            exact ⟨b, by rw [hκ'top, hκ'le i le_rfl]⟩
          · obtain ⟨ρ, hρ⟩ := hκ.2.1 i (by omega)
            exact ⟨ρ, by rw [hκ'le (i + 1) (by omega), hκ'le i (by omega), hρ]⟩
        · intro i hi
          by_cases hij : i = j + 1
          · subst hij
            rw [hκ'top]
            exact hanti
          · rw [hκ'le i (by omega)]
            exact hκ.2.2 i (by omega)
      have hvE : v ∈ Eig D (j + 1) κ' := by
        rw [lp_mem_Eig]
        intro i hi
        by_cases hij : i = j + 1
        · subst hij
          rw [hκ'top]
          exact hcas
        · rw [hκ'le i (by omega)]
          exact (lp_mem_Eig D j κ v).mp hv i (by omega)
      exact Submodule.mem_iSup_of_mem κ' (Submodule.mem_iSup_of_mem hpath hvE)
    · intro κ hκ z hz μ hz0 hzw
      have hκj : PathTo lam2 j κ :=
        ⟨hκ.1, fun i hi => hκ.2.1 i (by omega), fun i hi => hκ.2.2 i (by omega)⟩
      have hzj : z ∈ Eig D j κ := lp_Eig_mono j κ hz
      obtain ⟨b, hμ, hanti, hcas⟩ := lp_key hDom H j (by omega) κ (ihuniq κ hκj) z hzj hz0 μ hzw
      obtain ⟨ρ, hρ⟩ := hκ.2.1 j (by omega)
      have hcas2 : casOp (D (j + 1)) z = ((casVal (κ (j + 1)) : ℤ) : K) • z :=
        (lp_mem_Eig D (j + 1) κ z).mp hz (j + 1) le_rfl
      have heq : casVal (κ j + Pi.single b 1) = casVal (κ j + Pi.single ρ 1) := by
        rw [← hρ]
        have h1 : ((casVal (κ j + Pi.single b 1) : ℤ) : K) • z = ((casVal (κ (j + 1)) : ℤ) : K) • z := by
          rw [← hcas, ← hcas2]
        have h2 := smul_left_injective K hz0 h1
        exact_mod_cast h2
      have hbρ := lp_content_inj (κ j) (hκ.2.2 j (by omega)) b ρ heq
      rw [hμ, hρ, hbρ]
end Formalism.CohomologicalDescent.LP
