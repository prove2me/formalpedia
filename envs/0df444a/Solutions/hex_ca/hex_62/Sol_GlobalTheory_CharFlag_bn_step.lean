-- Prove2me | solution 1 for GlobalTheory.CharFlag.bn_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:07:06.2817+00:00
-- url     : https://prove2.me/submissions/407a6946-b67c-483f-a69b-974c130a73d5

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_b4.hex_a0.Thm_GlobalTheory_CharFlag_charpoly_split
import Theorems.hex_5c.hex_8d.Thm_GlobalTheory_CharFlag_ss_of_min
import Theorems.hex_69.hex_36.Thm_P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71
import Theorems.hex_e4.hex_38.Thm_GlobalTheory_CharFlag_exists_ss
import Theorems.hex_42.hex_8b.Thm_GlobalTheory_CharFlag_exists_sum_chars
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a5.hex_25.Thm_GlobalTheory_SSRank_bn_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution [FiniteDimensional k V] {A : Type} [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    (π : Representation k Γ V) (α : Representation k Γ A) {t : ℕ} (ψ : Fin t → Γ →* kˣ) (S : Submodule k V)
    (hS : Stab π S) (hS0 : S ≠ ⊥) (hmin : ∀ S' : Submodule k V, S' ≤ S → Stab π S' → S' = ⊥ ∨ S' = S)
    (hno : ∀ s, ∀ x ∈ S, (∀ g, π g x = ((ψ s g : kˣ) : k) • x) → x = 0)
    (h : ∀ g, LinearMap.charpoly (π g) = LinearMap.charpoly (α g) * ∏ s, (X - C ((ψ s g : kˣ) : k))) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module k B) (_ : FiniteDimensional k B) (β : Representation k Γ B),
      ∀ g, LinearMap.charpoly (α g) = LinearMap.charpoly (subRep π S hS g) * LinearMap.charpoly (β g) := by
  have hsimple : ∀ W : Submodule k S, Stab (subRep π S hS) W → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    have hinj := Submodule.map_injective_of_injective S.subtype_injective
    rcases hmin (W.map S.subtype) (Submodule.map_subtype_le S W) (by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, hW g x hx, rfl⟩) with h0 | h0
    · exact Or.inl (hinj (by rw [h0, Submodule.map_bot]))
    · exact Or.inr (hinj (by rw [h0, Submodule.map_top, Submodule.range_subtype]))
  obtain ⟨sQ, hQ1, hQ2⟩ := exists_ss (quotRep π S hS)
  obtain ⟨sA, hA1, hA2⟩ := exists_ss α
  obtain ⟨B, _, _, _, δ, hδ1, hδ2, hδ3⟩ := exists_sum_chars (V := S) t ψ
  obtain ⟨e, he⟩ := GlobalTheory.SSRank.bn_gen ((subRep π S hS).prod sQ) (sA.prod δ)
    (ss_prod' _ _ (ss_of_min _ hsimple) hQ1) (ss_prod' _ _ hA1 hδ1) fun g => by
      change LinearMap.charpoly ((subRep π S hS g).prodMap (sQ g)) = LinearMap.charpoly ((sA g).prodMap (δ g))
      rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap, hQ2, hA2, hδ2, ← h, ← charpoly_split]
  let j : S →ₗ[k] A × B := e.toLinearMap ∘ₗ LinearMap.inl k S (V ⧸ S)
  have hj : ∀ g x, j (subRep π S hS g x) = (sA g (j x).1, δ g (j x).2) := fun g x => by
    have := LinearMap.congr_fun (he g) (x, 0)
    have h0 : ((subRep π S hS).prod sQ) g (x, 0) = (subRep π S hS g x, 0) :=
      Prod.ext rfl (map_zero (sQ g))
    rw [LinearMap.comp_apply, h0] at this
    exact this
  have h2 : LinearMap.snd k A B ∘ₗ j = 0 := by
    refine hδ3 (subRep π S hS) _ (fun g x => congrArg Prod.snd (hj g x)) fun s φ hφ => ?_
    rcases hsimple (LinearMap.ker φ) (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hφ, hx, smul_zero]) with h0 | h0
    · exfalso
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).1 hS0
      refine hx0 (hno s x hx fun g => ?_)
      have : subRep π S hS g ⟨x, hx⟩ = ((ψ s g : kˣ) : k) • ⟨x, hx⟩ :=
        LinearMap.ker_eq_bot.1 h0 (by rw [hφ, map_smul])
      exact congrArg Subtype.val this
    · exact LinearMap.ker_eq_top.1 h0
  let f : S →ₗ[k] A := LinearMap.fst k A B ∘ₗ j
  have hf : ∀ g x, f (subRep π S hS g x) = sA g (f x) := fun g x => congrArg Prod.fst (hj g x)
  have hfi : Function.Injective f := fun x y hxy =>
    LinearMap.inl_injective (e.injective (Prod.ext hxy
      ((LinearMap.congr_fun h2 x).trans (LinearMap.congr_fun h2 y).symm)))
  have hR : Stab sA (LinearMap.range f) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, hf g x⟩
  refine ⟨A ⧸ LinearMap.range f, inferInstance, inferInstance, inferInstance, quotRep sA _ hR, fun g => ?_⟩
  rw [← hA2, charpoly_split sA _ hR, ← LinearEquiv.charpoly_conj (LinearEquiv.ofInjective f hfi) (subRep π S hS g)]
  congr 2
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (LinearEquiv.ofInjective f hfi).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact Subtype.ext (hf g x).symm
end GlobalTheory.CharFlag
