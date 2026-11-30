-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFrameIndep.linearIndependent_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:48.973181+00:00
-- url     : https://prove2.me/submissions/25f2b7dc-5d05-4867-b7d3-1e0daa763474

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFrameIndep
namespace GlobalTheory.CompanionTheory.Ar.LieFrameIndep
theorem _root_.solution {Ω C E EC : Type} [Field Ω] [Field C] [AddCommGroup E] [Module Ω E]
    [AddCommGroup EC] [Module C EC] (A : Subring Ω) (ρ : A →+* C) (P : Submodule A E) (ev : P →+ EC)
    (hsm : ∀ (a : A) (e : P), ev (a • e) = ρ a • ev e) (hspan : Submodule.span C (Set.range ev) = ⊤)
    {g n : ℕ} (b : Fin g → E) (hP : P = Submodule.span A (Set.range b))
    (hfin : Module.finrank C EC = g) (S : Finset (Fin g)) (c : Fin n → E) (hc : LinearIndependent Ω c)
    (hL : Submodule.span A (b '' S) = Submodule.span A (Set.range c))
    (w : Fin n → EC) (hw : ∀ i, ∃ he : c i ∈ P, ev ⟨c i, he⟩ = w i) : LinearIndependent C w := by
  subst hP
  have hbm : ∀ k, b k ∈ Submodule.span A (Set.range b) := fun k => Submodule.subset_span ⟨k, rfl⟩
  let v : Fin g → EC := fun k => ev ⟨b k, hbm k⟩
  have hcomb : ∀ {J : Type} [Fintype J] (f : J → Fin g) (t : J → A)
      (he : ∑ i, t i • b (f i) ∈ Submodule.span A (Set.range b)),
      ev ⟨∑ i, t i • b (f i), he⟩ = ∑ i, ρ (t i) • v (f i) := by
    intro J _ f t he
    have : (⟨∑ i, t i • b (f i), he⟩ : Submodule.span A (Set.range b)) =
        ∑ i, t i • (⟨b (f i), hbm _⟩ : Submodule.span A (Set.range b)) := by
      apply Subtype.ext
      simp
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => hsm _ _
  have hvspan : ⊤ ≤ Submodule.span C (Set.range v) := by
    rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨e, he⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 he
    have := hcomb (fun i => i) t he
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv : LinearIndependent C v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hvspan (by simp [hfin])
  have hvS : LinearIndependent C (fun k : S => v k) := hv.comp _ Subtype.val_injective
  have himg : b '' S = Set.range (fun k : S => b k) := by
    ext y
    simp
  rw [himg] at hL
  have hcm : ∀ i, c i ∈ Submodule.span A (Set.range fun k : S => b k) := fun i => by
    rw [hL]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hbS : ∀ k : S, b k ∈ Submodule.span A (Set.range c) := fun k => by
    rw [← hL]
    exact Submodule.subset_span ⟨k, rfl⟩
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun A).1 (hcm i)
  choose d hd using fun k => (Submodule.mem_span_range_iff_exists_fun A).1 (hbS k)
  have hdelta : ∀ i j, ∑ k, a i k * d k j = if i = j then 1 else 0 := by
    intro i j
    have hexp : ∑ j, (∑ k, a i k * d k j) • c j = c i := by
      conv_rhs => rw [← ha i]
      simp only [← hd, Finset.smul_sum, Finset.sum_smul, mul_smul]
      exact Finset.sum_comm
    have hz : ∑ j, (((∑ k, a i k * d k j : A) : Ω) - if i = j then 1 else 0) • c j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [sub_eq_zero]
      exact hexp
    have := Fintype.linearIndependent_iff.1 hc _ hz j
    apply Subtype.ext
    rw [sub_eq_zero] at this
    rw [this]
    split_ifs <;> simp
  have hwexp : ∀ i, w i = ∑ k : S, ρ (a i k) • v k := by
    intro i
    obtain ⟨he, hev⟩ := hw i
    rw [← hev]
    have hmem : ∑ k : S, a i k • b k ∈ Submodule.span A (Set.range b) := by
      rw [ha i]
      exact he
    rw [← hcomb (fun k : S => (k : Fin g)) (a i) hmem]
    congr 2
    exact (ha i).symm
  rw [Fintype.linearIndependent_iff]
  intro l hl j
  have hk : ∀ k : S, ∑ i, l i * ρ (a i k) = 0 := by
    refine Fintype.linearIndependent_iff.1 hvS _ ?_
    rw [← hl]
    simp only [hwexp, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  calc l j = ∑ i, l i * ρ (∑ k, a i k * d k j) := by
        simp only [hdelta]
        simp [apply_ite ρ]
    _ = ∑ k : S, (∑ i, l i * ρ (a i k)) * ρ (d k j) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, _root_.mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hk]
end GlobalTheory.CompanionTheory.Ar.LieFrameIndep
