-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:26.352953+00:00
-- url     : https://prove2.me/submissions/07df6a05-4426-477f-ba49-9f0332f942e1

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange
import Theorems.hex_88.hex_65.Thm_GlobalTheory_BadShare_RxStep_comm_val
import Theorems.hex_88.hex_de.Thm_GlobalTheory_BadShare_RxStep_edge_iff
import Theorems.hex_12.hex_ef.Thm_GlobalTheory_BadShare_RxStep_chi_eq
import Theorems.hex_f3.hex_ea.Thm_GlobalTheory_BadShare_RxStep_mem_of_val
import Theorems.hex_a4.hex_6c.Thm_GlobalTheory_T_levelDatum_submonoid_chi_mul_unipotent
import Theorems.hex_56.hex_8a.Thm_GlobalTheory_T_representation_root_subgroup_exchange
import Theorems.hex_63.hex_61.Thm_GlobalTheory_T_subgroupCharacterIdempotent_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M)
    (L : Lev g N) (hL : L.sharp = true) (i : Fin N) (hs : L.s = i + 1) (J' : Subgroup (GG g N))
    (hJ' : ∀ u, u ∈ J' ↔ IsUp g N u ∧ ∀ b : Fin N, L.s ≤ b → (b : ℕ) < L.s + L.k → u.val i b = 0)
    (n : ℕ) (v : Fin n → M) (hv : LinearIndependent ℂ v) (he : ∀ m, ∀ u ∈ J', ρ u (v m) = L.chi u • v m) :
    n ≤ rk ρ L.e := by
  obtain ⟨m1, mm, c1, cm, -⟩ := GlobalTheory.T.levelDatum_submonoid_chi_mul_unipotent g N L
  let j : Fin N := ⟨L.s + L.k, L.hk⟩
  have hj : (j : ℕ) = L.s + L.k := rfl
  let W : Fin N → Prop := fun a => L.s ≤ a ∧ (a : ℕ) < L.s + L.k
  have hiW : ¬ W i := by simp only [W]; omega
  have hjW : ¬ W j := by simp only [W]; omega
  have hij : L.Edge i j := by rw [edge_iff L hL]; omega
  have hji : j ≠ i := by intro e; rw [e] at hj; omega
  let J : Subgroup (GG g N) := sgOf L.Mem m1 mm
  let X : Subgroup (GG g N) := rowGrp i W hiW
  let Y : Subgroup (GG g N) := colGrp j W hjW
  have hXJ : ∀ x ∈ X, L.Mem x ∧ L.chi x = 1 := by
    rintro x ⟨ξ, h, hx⟩
    refine ⟨mem_of_val L x _ hx ?_ ?_, ?_⟩
    · intro a b hab
      rw [Matrix.vecMulVec_apply]
      by_cases ha : a = i
      · rw [h b (by simp only [W]; subst ha; have := Fin.le_def.1 hab; omega), mul_zero]
      · rw [Pi.single_eq_of_ne ha, zero_mul]
    · intro a b _ _ hb
      rw [Matrix.vecMulVec_apply, h b (by simp only [W]; omega), mul_zero]
    · rw [chi_eq L hL x _ hx i j hij, Matrix.vecMulVec_apply, h j hjW]
      · simp
      · intro a b hab _
        rw [edge_iff L hL] at hab
        rw [Matrix.vecMulVec_apply]
        by_cases ha : a = i
        · rw [h b (by simp only [W]; subst ha; omega), mul_zero]
        · rw [Pi.single_eq_of_ne ha, zero_mul]
  have hYJ : ∀ y ∈ Y, y ∈ J' ∧ L.chi y = 1 := by
    rintro y ⟨η, h, hy⟩
    have hD : ∀ a b : Fin N, b ≤ a → Matrix.vecMulVec η (Pi.single j (1 : ZMod g)) a b = 0 := by
      intro a b hab
      rw [Matrix.vecMulVec_apply]
      by_cases hb : b = j
      · rw [h a (by simp only [W]; subst hb; have := Fin.le_def.1 hab; omega), zero_mul]
      · rw [Pi.single_eq_of_ne hb, mul_zero]
    refine ⟨(hJ' y).2 ⟨⟨fun a => ?_, fun a b hab => ?_⟩, fun b hb hb' => ?_⟩, ?_⟩
    · rw [hy, Matrix.add_apply, hD a a le_rfl]; simp
    · rw [hy, Matrix.add_apply, hD a b hab.le, Matrix.one_apply_ne hab.ne']; simp
    · rw [hy, Matrix.add_apply, Matrix.vecMulVec_apply, h i hiW,
        Matrix.one_apply_ne (by intro e; rw [← e] at hb; omega)]; simp
    · rw [chi_eq L hL y _ hy i j hij, Matrix.vecMulVec_apply, h i hiW]
      · simp
      · intro a b hab _
        rw [edge_iff L hL] at hab
        rw [Matrix.vecMulVec_apply]
        by_cases hb : b = j
        · rw [h a (by simp only [W]; subst hb; omega), zero_mul]
        · rw [Pi.single_eq_of_ne hb, mul_zero]
  have hdec : ∀ u, L.Mem u → ∃ x ∈ X, u * x ∈ J ⊓ J' := by
    intro u hu
    let ξ : Fin N → ZMod g := fun a => if W a then - u.val i a else 0
    have h0 : ∀ a, ¬ W a → ξ a = 0 := fun a ha => if_neg ha
    have hd : ξ ⬝ᵥ Pi.single i 1 = 0 := by simp [h0 i hiW]
    have hx : tv (Pi.single i 1) ξ hd ∈ X := ⟨ξ, h0, rfl⟩
    have hm := mm _ _ hu (hXJ _ hx).1
    refine ⟨_, hx, hm, (hJ' _).2 ⟨hm.1, fun b hb hb' => ?_⟩⟩
    show (u.val * (1 + Matrix.vecMulVec (Pi.single i 1) ξ)) i b = 0
    have : ξ b = - u.val i b := if_pos ⟨hb, hb'⟩
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, Matrix.add_apply, Matrix.vecMulVec_apply, this]
    simp [hu.1.1 i]
  have hcomm : ∀ (x y : GG g N) (ξ η : Fin N → ZMod g), (∀ a, ¬ W a → ξ a = 0) →
      x.val = 1 + Matrix.vecMulVec (Pi.single i 1) ξ → y.val = 1 + Matrix.vecMulVec η (Pi.single j 1) →
      y⁻¹ * x⁻¹ * y * x ∈ J ⊓ J' ∧ L.chi (y⁻¹ * x⁻¹ * y * x) = L.ψ (L.co i * -(ξ ⬝ᵥ η)) := by
    intro x y ξ η h hx hy
    have hc := comm_val x y _ _ ξ η hx hy (by simp [h i hiW]) (by simp [Pi.single_eq_of_ne hji.symm])
    have hD : ∀ a b : Fin N, a ≠ i ∨ b ≠ j →
        Matrix.vecMulVec (Pi.single i (1 : ZMod g)) (-(ξ ⬝ᵥ η) • Pi.single j (1 : ZMod g)) a b = 0 := by
      rintro a b (ha | hb)
      · rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne ha, zero_mul]
      · rw [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero, mul_zero]
    have hm : L.Mem (y⁻¹ * x⁻¹ * y * x) := by
      refine mem_of_val L _ _ hc (fun a b hab => hD a b ?_) (fun a b ha _ _ => hD a b (Or.inl ?_))
      · by_contra hcon
        push_neg at hcon
        rw [hcon.1, hcon.2, Fin.le_def] at hab
        omega
      · intro e; rw [e] at ha; omega
    refine ⟨⟨hm, (hJ' _).2 ⟨hm.1, fun b hb hb' => ?_⟩⟩, ?_⟩
    · rw [hc, Matrix.add_apply, hD i b (Or.inr (by intro e; rw [e] at hb'; omega)),
        Matrix.one_apply_ne (by intro e; rw [← e] at hb; omega)]; simp
    · rw [chi_eq L hL _ _ hc i j hij (fun a b _ h => hD a b h), Matrix.vecMulVec_apply]
      simp
  obtain ⟨w, hw, hw'⟩ := GlobalTheory.T.representation_root_subgroup_exchange (GG g N) M ρ (J ⊓ J') X Y L.chi
    (by
      rintro x ⟨ξ, h, hx⟩ hB
      have : ξ = 0 := by
        funext b
        by_cases hb : W b
        · have := ((hJ' x).1 hB.2).2 b hb.1 hb.2
          rw [hx, Matrix.add_apply, Matrix.one_apply_ne (by intro e; rw [← e] at hb; exact hiW hb),
            Matrix.vecMulVec_apply] at this
          simpa using this
        · exact h b hb
      apply Units.ext
      rw [hx, this]; simp)
    (by
      intro b hb x hx
      have hbx : b * x ∈ J := J.mul_mem hb.1 (hXJ x hx).1
      obtain ⟨x', hx', hb'⟩ := hdec _ (J.inv_mem hbx)
      refine ⟨x', hx', ((b * x)⁻¹ * x')⁻¹, Subgroup.inv_mem _ hb', by group, ?_⟩
      have e : x' * ((b * x)⁻¹ * x')⁻¹ = b * x := by group
      have h1 := cm _ _ (hXJ x' hx').1 (J.inv_mem hb'.1)
      rw [e, cm _ _ hb.1 (hXJ x hx).1, (hXJ x hx).2, (hXJ x' hx').2] at h1
      simpa using h1.symm)
    (by
      rintro x ⟨ξ, h, hx⟩ y ⟨η, _, hy⟩
      exact (hcomm x y ξ η h hx hy).1)
    (by
      rintro x ⟨ξ, h, hx⟩ x' ⟨ξ', h', hx'⟩ hne
      have hξ : ξ ≠ ξ' := by
        intro e; apply hne; apply Units.ext; rw [hx, hx', e]
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
      have haW : W a := by
        by_contra hc; exact ha (by rw [h a hc, h' a hc])
      obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 L.hψ
      have hc : (L.co i : ZMod g) * (ξ' a - ξ a) ≠ 0 := mul_ne_zero (L.co i).ne_zero (sub_ne_zero.2 ha.symm)
      let η : Fin N → ZMod g := Pi.single a (t / ((L.co i : ZMod g) * (ξ' a - ξ a)))
      have h0 : ∀ b, ¬ W b → η b = 0 := fun b hb => Pi.single_eq_of_ne (by intro e; rw [e] at hb; exact hb haW) _
      have hd : (Pi.single j 1 : Fin N → ZMod g) ⬝ᵥ η = 0 := by simp [h0 j hjW]
      refine ⟨tv η (Pi.single j 1) hd, ⟨η, h0, rfl⟩, ?_⟩
      rw [(hcomm x _ ξ η h hx rfl).2, (hcomm x' _ ξ' η h' hx' rfl).2]
      intro e
      apply ht
      have e2 : (L.co i : ZMod g) * -(ξ ⬝ᵥ η) = t + L.co i * -(ξ' ⬝ᵥ η) := by
        simp only [η, dotProduct_single]
        have h3 := left_ne_zero_of_mul hc
        have h4 := right_ne_zero_of_mul hc
        field_simp
        ring
      rw [e2, AddChar.map_add_eq_mul] at e
      have hn : L.ψ (L.co i * -(ξ' ⬝ᵥ η)) ≠ 0 := by
        intro h5
        have := L.ψ.map_add_eq_mul (L.co i * -(ξ' ⬝ᵥ η)) (-(L.co i * -(ξ' ⬝ᵥ η)))
        rw [h5] at this
        simp at this
      exact mul_right_cancel₀ hn (by rw [e, one_mul]))
    n v hv
    (fun m => ⟨fun b hb => he m b hb.2, fun y hy => by rw [he m y (hYJ y hy).1, (hYJ y hy).2, one_smul]⟩)
  refine (GlobalTheory.T.subgroupCharacterIdempotent_properties (GG g N) M ρ L.Mem L.chi m1 mm c1 cm).2.2.2 n w hw ?_
  intro m u hu
  obtain ⟨x, hx, hb⟩ := hdec u hu
  have e : u = (u * x) * x⁻¹ := by group
  have h1 := cm _ _ hu (hXJ x hx).1
  rw [(hXJ x hx).2, mul_one] at h1
  calc ρ u (w m) = ρ (u * x) (ρ x⁻¹ (w m)) := by rw [← Module.End.mul_apply, ← map_mul, ← e]
    _ = _ := by rw [(hw' m).2 _ (X.inv_mem hx), (hw' m).1 _ hb, h1]
end GlobalTheory.BadShare.RxStep
