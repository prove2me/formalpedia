-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.mackeyAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:16.937394+00:00
-- url     : https://prove2.me/submissions/eecf1f99-f74c-447e-8878-96acbebc30ab

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_87.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatDecompositionTwoBlocksStatement
import Definitions.hex_72.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatDecompositionUniqueStatement
import Definitions.hex_60.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalVanishingStatement
import Definitions.hex_5d.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityInnerProductStatement
import Definitions.hex_c4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraCharacterStatement
import Definitions.hex_a4.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerInnerProductStatement
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerProductCuspidalIsoStatement
import Definitions.hex_9e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MackeyInnerProductStatement
import Definitions.hex_f4.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationMatrixPropertiesStatement
import Definitions.hex_f2.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SamePartitionStatementStatement
import Definitions.hex_7f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Transp
import Definitions.hex_41.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MackeyFormulaAll
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_pm_mul
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_pm_inv
import Theorems.hex_f5.hex_a8.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_pm_mem_parab
import Theorems.hex_05.hex_c1.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_exists_equiv_of_fibres
import Theorems.hex_41.hex_63.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_term_same
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_term_split
import Theorems.hex_1b.hex_c5.Thm_GlobalTheory_CompanionTheory_TyFin_MackeyCuspidal_exists_perm_of_cuspIso
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_T_bruhat_decomposition_two_blocks
import Theorems.hex_f8.hex_c2.Thm_GlobalTheory_T_bruhat_decomposition_unique
import Theorems.hex_e1.hex_60.Thm_GlobalTheory_T_frobenius_reciprocity_inner_product
import Theorems.hex_ce.hex_67.Thm_GlobalTheory_T_harish_chandra_character
import Theorems.hex_d9.hex_7a.Thm_GlobalTheory_T_intertwiner_inner_product
import Theorems.hex_83.hex_f9.Thm_GlobalTheory_T_mackey_inner_product
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open CategoryTheory
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory.CompanionTheory.TyFin.MackeyCuspidal
namespace GlobalTheory.CompanionTheory.TyFin
theorem _root_.solution : ReciprocityTheory.Ty.Fin.St.MackeyAll := by
  intro K _ _ _ n s s' b b' lam mu hb hb' hl hm
  classical
  let R : Type := {π : Fin s ≃ Fin s' // ∃ σ : Equiv.Perm (Fin n), b' ∘ σ = π ∘ b}
  let sig : R → Equiv.Perm (Fin n) := fun r => r.2.choose
  have hsig : ∀ r : R, b' ∘ sig r = r.1 ∘ b := fun r => r.2.choose_spec
  obtain ⟨hA, hAc⟩ := GlobalTheory.T.harish_chandra_character K (Fin n) s b lam
  obtain ⟨hB, hBc⟩ := GlobalTheory.T.harish_chandra_character K (Fin n) s' b' mu
  have hcl : ∀ x g : GL (Fin n) K, (hcRep K b' mu).character (x * g * x⁻¹) =
      (hcRep K b' mu).character g := by
    intro x g
    simp only [Representation.character, map_mul]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hdist : ∀ r r' : R, (∃ β ∈ parab K b', ∃ α ∈ parab K b,
      pm K (sig r') = β * pm K (sig r) * α) → r = r' := by
    rintro r r' ⟨β, hβ, α, hα, he⟩
    have hu := GlobalTheory.T.bruhat_decomposition_unique K (Fin n) s s' b b' (sig r) (sig r') ⟨β, hβ, α, hα, he⟩
    apply Subtype.ext
    apply Equiv.ext
    intro c
    obtain ⟨i0, hi0⟩ := hb c
    have hne : Nonempty {i // b i = c ∧ b' (sig r i) = r.1 c} :=
      ⟨⟨i0, hi0, by rw [← hi0]; exact congrFun (hsig r) i0⟩⟩
    have pos := Fintype.card_pos_iff.2 hne
    rw [hu c (r.1 c)] at pos
    obtain ⟨⟨i, hi, hi'⟩⟩ := Fintype.card_pos_iff.1 pos
    have h1 := congrFun (hsig r') i
    simp only [Function.comp_apply] at h1
    rw [hi', hi] at h1
    exact h1
  have hcover : ∀ x : GL (Fin n) K, (∃ r : R, ∃ β ∈ parab K b', ∃ α ∈ parab K b,
        x = β * pm K (sig r) * α) ∨
      ∃ y, (∃ β ∈ parab K b', ∃ α ∈ parab K b, x = β * y * α) ∧
        ip ((parab K b ⊓ cj y (parab K b') : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K))
          (hcFun b fun c => (lam c).character)
          (fun h => hcFun b' (fun c => (mu c).character) (y * h * y⁻¹)) = 0 := by
    intro x
    obtain ⟨σ, β, hβ, α, hα, rfl⟩ := (GlobalTheory.T.bruhat_decomposition_two_blocks K n).1 s s' b b' x
    by_cases hf : ∀ i j, b i = b j ↔ b' (σ i) = b' (σ j)
    · left
      obtain ⟨π, hπ⟩ := exists_equiv_of_fibres b (b' ∘ σ) hb (hb'.comp σ.surjective) hf
      let r : R := ⟨π, σ, hπ⟩
      refine ⟨r, β * pm K (σ * (sig r)⁻¹), mul_mem hβ (pm_mem_parab b' _ fun i => ?_), α, hα, ?_⟩
      · have h1 := congrFun hπ ((sig r)⁻¹ i)
        have h2 := congrFun (hsig r) ((sig r)⁻¹ i)
        have h3 : sig r ((sig r)⁻¹ i) = i := by simp
        simp only [Function.comp_apply] at h1 h2
        rw [h3] at h2
        rw [Equiv.Perm.mul_apply, h1]
        exact h2.symm
      · rw [pm_mul, ← pm_inv]
        group
    · right
      exact ⟨pm K σ, ⟨β, hβ, α, hα, rfl⟩, term_split b b' lam mu σ (fun c => (hl c).2)
        (fun c => (hm c).2) hf⟩
  apply Nat.cast_injective (R := ℂ)
  rw [GlobalTheory.T.intertwiner_inner_product (GL (Fin n) K) _ _ (hcRep K b lam) (hcRep K b' mu), hA,
    (GlobalTheory.T.frobenius_reciprocity_inner_product (GL (Fin n) K) (parab K b) _ _ hcl).1, hB,
    GlobalTheory.T.mackey_inner_product (GL (Fin n) K) (parab K b) (parab K b') _ _ hAc hBc R
      (fun r => pm K (sig r)) hdist hcover]
  have hterm : ∀ r : R, ip ((parab K b ⊓ cj (pm K (sig r)) (parab K b') :
      Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K))
      (hcFun b fun c => (lam c).character)
      (fun x => hcFun b' (fun c => (mu c).character) (pm K (sig r) * x * (pm K (sig r))⁻¹)) =
      if ∀ c, CuspIso K (lam c) (mu (r.1 c)) then 1 else 0 := fun r =>
    term_same b b' lam mu (sig r) r.1 (hsig r) (fun c => (hl c).1) (fun c => (hm c).1)
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_boole]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun r => ⟨r.1.1, r.2⟩,
    fun p => ⟨⟨p.1, exists_perm_of_cuspIso b b' lam mu p.1 p.2⟩, p.2⟩, fun _ => rfl, fun _ => rfl⟩
end GlobalTheory.CompanionTheory.TyFin
