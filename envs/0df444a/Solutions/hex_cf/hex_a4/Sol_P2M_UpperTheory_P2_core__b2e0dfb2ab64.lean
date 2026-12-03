-- Prove2me | solution 1 for P2M_UpperTheory_P2_core__b2e0dfb2ab64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:57:06.456615+00:00
-- url     : https://prove2.me/submissions/c03c215e-6ad3-4bf9-b160-eca1f697e039

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore
import Theorems.hex_e5.hex_ca.Thm_UpperTheory_P2_pull_cup
import Theorems.hex_c9.hex_ce.Thm_UpperTheory_P2_cast_neg
import Theorems.hex_42.hex_8e.Thm_UpperTheory_P2_bd
import Theorems.hex_bb.hex_64.Thm_P2M_UpperTheory_P2_cast_add__eb4ac25d9a76
import Theorems.hex_79.hex_d1.Thm_P2M_UpperTheory_P2_cast_zero__79523cd050e9
import Theorems.hex_08.hex_75.Thm_UpperTheory_P2_pull_cast
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_fa.hex_8a.Thm_UpperTheory_mayerVietorisConnecting_exists_unique_additive_exact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
variable {E X W₁ W₂ : Spc} (π : X ⟶ E) (f₁ : W₁ ⟶ X) (f₂ : W₂ ⟶ X)
namespace UpperTheory.P2
theorem _root_.solution (hc : Cover2 (ZMod q) f₁ f₂) (ξ : Ht q X (1 + 1) 1) (κ : Ht q (pullback f₁ f₂) 1 1)
    (h₁ : ∀ i, Eqv _ (f₁ ≫ π) (tw q i)) (h₂ : ∀ i, Eqv _ (f₂ ≫ π) (tw q i))
    (hK : ∀ m j : ℤ, Function.Bijective fun p : Ht q E (m + 1) (j + 1) × Ht q E m j =>
      pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ p.1 + cup q (pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ p.2) κ)
    (hd : IsMVd f₁ f₂ (tw q 1) 1 κ ξ ∨ IsMVd f₁ f₂ (tw q 1) 1 κ (-ξ)) (m j : ℤ) (hm : m + (1 + 1) = m + 1 + 1) :
    Function.Bijective fun p : Ht q E (m + 1 + 1) (j + 1) × Ht q E m j =>
      pull _ π _ _ p.1 + (cup q (pull _ π _ _ p.2) ξ).cast hm rfl := by
  set r := pullback.fst f₁ f₂ ≫ f₁ ≫ π with hr
  have hr2 : pullback.snd f₁ f₂ ≫ f₂ ≫ π = r := by
    rw [hr, ← Category.assoc, ← Category.assoc, pullback.condition]
  have M1 := (UpperTheory.mayerVietorisConnecting_exists_unique_additive_exact (ZMod q) (tw q 1) 1).1 f₁ f₂ hc
  have M2 := (UpperTheory.mayerVietorisConnecting_exists_unique_additive_exact (ZMod q) (tw q (j + 1)) (m + 1)).1 f₁ f₂ hc
  have hξ : pull _ f₁ _ _ ξ = 0 ∧ pull _ f₂ _ _ ξ = 0 := by
    rcases hd with hd | hd
    · exact (M1.2.2.2.2.1 _).2 ⟨_, hd⟩
    · have := (M1.2.2.2.2.1 _).2 ⟨_, hd⟩
      simpa using this
  set C : Ht q E m j → Ht q X (m + 1 + 1) (j + 1) := fun b => (cup q (pull _ π _ _ b) ξ).cast hm rfl with hC
  have Cadd : ∀ b b', C (b + b') = C b + C b' := by
    intro b b'
    simp only [hC, map_add, AddMonoidHom.add_apply, cast_add']
  have Cneg : ∀ b, C (-b) = - C b := by
    intro b
    simp only [hC, map_neg, AddMonoidHom.neg_apply, cast_neg]
  have hres₁ : ∀ b, pull _ f₁ _ _ (C b) = 0 := by
    intro b; simp only [hC]; rw [pull_cast, pull_cup, hξ.1, map_zero, cast_zero']
  have hres₂ : ∀ b, pull _ f₂ _ _ (C b) = 0 := by
    intro b; simp only [hC]; rw [pull_cast, pull_cup, hξ.2, map_zero, cast_zero']
  have hinjr : Function.Injective (pull (ZMod q) r (tw q (j + 1)) (m + 1 + 1)) := by
    intro a a' h
    have := (hK (m + 1) j).1 (a₁ := (a, 0)) (a₂ := (a', 0)) (by simpa using h)
    exact congrArg Prod.fst this
  have pr₁ : ∀ {n i} (a : Ht q E n i), pull _ (pullback.fst f₁ f₂) _ _ (pull _ (f₁ ≫ π) _ _ a) = pull _ r _ _ a := by
    intro n i a; rw [← pull_comp]
  have pr₂ : ∀ {n i} (a : Ht q E n i), pull _ (pullback.snd f₁ f₂) _ _ (pull _ (f₂ ≫ π) _ _ a) = pull _ r _ _ a := by
    intro n i a; rw [← pull_comp, hr2]
  have bdC : ∀ b, IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) (cup q (pull _ r _ _ b) κ) (C b) ∨
      IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) (cup q (pull _ r _ _ b) κ) (-C b) := fun b => bd π f₁ f₂ hc ξ κ hd b
  constructor
  ·
    have ker : ∀ a b, pull _ π _ _ a + C b = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have h1 := congrArg (pull _ f₁ _ _) h
      rw [map_add, hres₁, add_zero, map_zero, ← pull_comp] at h1
      have ha : a = 0 := (injective_iff_map_eq_zero _).1 ((h₁ (j + 1) (m + 1 + 1)).1) a h1
      subst ha
      rw [map_zero, zero_add] at h
      refine ⟨rfl, ?_⟩
      have hz : ∃ α β, cup q (pull _ r _ _ b) κ = pull _ (pullback.fst f₁ f₂) _ _ α - pull _ (pullback.snd f₁ f₂) _ _ β := by
        rcases bdC b with hb | hb
        · exact (M2.2.2.2.1 _ _ hb).1 h
        · exact (M2.2.2.2.1 _ _ hb).1 (by rw [h, neg_zero])
      obtain ⟨α, β, hαβ⟩ := hz
      obtain ⟨α', rfl⟩ := (h₁ (j + 1) (m + 1)).2 α
      obtain ⟨β', rfl⟩ := (h₂ (j + 1) (m + 1)).2 β
      rw [pr₁, pr₂, ← map_sub] at hαβ
      have := (hK m j).1 (a₁ := (0, b)) (a₂ := (α' - β', 0)) (by simpa using hαβ)
      exact congrArg Prod.snd this
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have h0 : pull _ π _ _ (a - a') + C (b + -b') = 0 := by
      rw [map_sub, Cadd, Cneg]
      change pull _ π _ _ a + C b = pull _ π _ _ a' + C b' at h
      calc _ = (pull _ π _ _ a + C b) - (pull _ π _ _ a' + C b') := by abel
        _ = 0 := by rw [h, sub_self]
    obtain ⟨e1, e2⟩ := ker _ _ h0
    exact Prod.ext (sub_eq_zero.1 e1) (by simpa [← sub_eq_add_neg, sub_eq_zero] using e2)
  ·
    intro y
    obtain ⟨a₁, ha₁⟩ := (h₁ (j + 1) (m + 1 + 1)).2 (pull _ f₁ _ _ y)
    obtain ⟨a₂, ha₂⟩ := (h₂ (j + 1) (m + 1 + 1)).2 (pull _ f₂ _ _ y)
    have e : a₁ = a₂ := by
      apply hinjr
      rw [← pr₁, ← pr₂, ha₁, ha₂, ← pull_comp, ← pull_comp, pullback.condition]
    subst e
    have hz₁ : pull _ f₁ _ _ (y - pull _ π _ _ a₁) = 0 := by
      rw [map_sub, ← pull_comp, ha₁, sub_self]
    have hz₂ : pull _ f₂ _ _ (y - pull _ π _ _ a₁) = 0 := by
      rw [map_sub, ← pull_comp, ha₂, sub_self]
    obtain ⟨c, hcz⟩ := (M2.2.2.2.2.1 _).1 ⟨hz₁, hz₂⟩
    obtain ⟨⟨a', b⟩, hab⟩ := (hK m j).2 c
    simp only at hab
    obtain ⟨x₀, hx₀⟩ := M2.1 (pull _ r _ _ a')
    have hx0 : x₀ = 0 := (M2.2.2.2.1 _ _ hx₀).2 ⟨pull _ (f₁ ≫ π) _ _ a', 0, by rw [pr₁, map_zero, sub_zero]⟩
    subst hx0
    rcases bdC b with hb | hb
    · have h3 := M2.2.2.1 _ _ _ _ hx₀ hb
      rw [hab, zero_add] at h3
      have h4 := M2.2.1 _ _ _ hcz h3
      exact ⟨(a₁, b), by simp only; rw [show (cup q (pull _ π _ _ b) ξ).cast hm rfl = C b from rfl, ← h4]; abel⟩
    · have h3 := M2.2.2.1 _ _ _ _ hx₀ hb
      rw [hab, zero_add] at h3
      have h4 := M2.2.1 _ _ _ hcz h3
      exact ⟨(a₁, -b), by simp only; rw [show (cup q (pull _ π _ _ (-b)) ξ).cast hm rfl = C (-b) from rfl, Cneg, ← h4]; abel⟩
end UpperTheory.P2
