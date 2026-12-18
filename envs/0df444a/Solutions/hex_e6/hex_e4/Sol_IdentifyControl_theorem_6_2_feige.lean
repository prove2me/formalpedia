-- Prove2me | solution 1 for IdentifyControl.theorem_6_2_feige
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:22:36.158212+00:00
-- url     : https://prove2.me/submissions/9150df01-42eb-4cca-85f3-7dc8bf326164

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_00.hex_c5.Def_SetCoverThreshold_SetCover_Complexity
import Definitions.hex_84.hex_66.Def_SetCoverThreshold_SetCover_Formula
import Definitions.hex_54.hex_c5.Def_SetCoverThreshold_SetCover_ProofSystem
import Definitions.hex_d7.hex_d4.Def_SetCoverThreshold_SetCover_PartitionSystem
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance
import Theorems.hex_4a.hex_56.Thm_SetCoverThreshold_SetCover_set_cover_threshold
import Theorems.hex_ac.hex_78.Thm_IdentifyControl_SCX_ident_approx_to_setCover

set_option autoImplicit false

open IdentifyControl SetCoverThreshold.SetCover

theorem theorem_6_2_feige_main (h211 : Thm211) (hRaz : RazRepetition) (hNaor : NaorPartitionSystems)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 1 / 2) (n₀ : ℕ)
    (hA : ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'], CookPvsNP.NP Sym' ⊆ LogLogTime Sym' := by
  obtain ⟨A, hAp, hspec⟩ := hA
  have hδ : 0 < (1 - 2 * c) / (2 * c) := div_pos (by linarith) (by linarith)
  have happ := SCX.ident_approx_to_setCover c _ hc hδ n₀ A hAp hspec
  have heq : (fun n : ℕ => c * (2 + (1 - 2 * c) / (2 * c)) * Real.log n) =
      (fun n : ℕ => (1 - (1 / 2 - c)) * Real.log n) := by
    funext n
    congr 1
    field_simp
    ring
  rw [heq] at happ
  exact set_cover_threshold h211 hRaz hNaor (1 / 2 - c) (by linarith) happ

theorem solution (h211 : Thm211) (hRaz : RazRepetition) (hNaor : NaorPartitionSystems)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 1 / 2) (n₀ : ℕ)
    (hA : ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'], CookPvsNP.NP Sym' ⊆ LogLogTime Sym' :=
  theorem_6_2_feige_main h211 hRaz hNaor c hc hc2 n₀ hA
