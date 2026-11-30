-- Prove2me | solution 1 for P2M_GlobalTheory_PsType_theta_emb__std_e99026a99fbb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:16:27.238789+00:00
-- url     : https://prove2.me/submissions/39648dae-a0e4-4496-90f0-9c8d9942c7b8

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_8e.hex_0f.Thm_GlobalTheory_PsType_BlockTheta_ev_mul_of_val
import Theorems.hex_a2.hex_83.Thm_GlobalTheory_PsType_BlockTheta_ev_of_triv_one
import Theorems.hex_50.hex_a1.Thm_GlobalTheory_PsType_BlockTheta_val_det_of_mem_KO
import Theorems.hex_b4.hex_96.Thm_GlobalTheory_PsType_BlockTheta_prod_ev_nxt
import Theorems.hex_fa.hex_24.Thm_GlobalTheory_PsType_BlockTheta_minor_castAdd
import Theorems.hex_d6.hex_35.Thm_GlobalTheory_PsType_BlockTheta_minor_natAdd
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_PsType_BlockTheta_nxt_natAdd
import Theorems.hex_e8.hex_62.Thm_GlobalTheory_PsType_BlockTheta_first_part
import Theorems.hex_3e.hex_02.Thm_GlobalTheory_T_leadingPrincipalMinor_mul_mod_conductor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory.PsType.BlockTheta
namespace GlobalTheory.PsType
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ), Ordered ψ → ∀ a ∈ grp (fun i => ψ (Fin.castAdd t i)), ∀ b ∈ grp (fun i => ψ (Fin.natAdd r i)), theta ψ (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) = theta (fun i => ψ (Fin.castAdd t i)) a * theta (fun i => ψ (Fin.natAdd r i)) b := by
  intro k _ _ _ _ r t ψ hord a ha b hb
  have hord₂ : Ordered (fun i => ψ (Fin.natAdd r i)) := by
    intro i a' b' j h1 h2 h3 x hx
    exact hord (Fin.natAdd r i) (Fin.natAdd r a') (Fin.natAdd r b') (Fin.natAdd r j) (by rw [Fin.le_def] at h1 ⊢; simp only [Fin.coe_natAdd]; omega) (by rw [Fin.le_def] at h2 ⊢; simp only [Fin.coe_natAdd]; omega)
      (by rw [Fin.le_def] at h3 ⊢; simp only [Fin.coe_natAdd]; omega) x hx
  have hda : valuation k a.val.det = 1 := val_det_of_mem_KO ha.1
  have hsplit : theta ψ (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) =
      (∏ i : Fin r, ev (ψ (Fin.castAdd t i) / nxt ψ (Fin.castAdd t i)) (minor a i)) *
        ((∏ j : Fin t, ev ((fun i => ψ (Fin.natAdd r i)) j / nxt (fun i => ψ (Fin.natAdd r i)) j) a.val.det) *
          theta (fun i => ψ (Fin.natAdd r i)) b) := by
    unfold theta
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [minor_castAdd]
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [minor_natAdd, nxt_natAdd]
      by_cases hT : Triv ((fun i => ψ (Fin.natAdd r i)) j / nxt (fun i => ψ (Fin.natAdd r i)) j) 1
      · rw [ev_of_triv_one _ hT, ev_of_triv_one _ hT, ev_of_triv_one _ hT, one_mul]
      · exact ev_mul_of_val _ hda ((GlobalTheory.T.leadingPrincipalMinor_mul_mod_conductor k t _ hord₂ j hT).1 b hb)
  rw [hsplit, prod_ev_nxt, ← mul_assoc, first_part]
end GlobalTheory.PsType
