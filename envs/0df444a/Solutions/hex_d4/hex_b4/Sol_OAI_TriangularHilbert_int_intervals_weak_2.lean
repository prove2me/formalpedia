-- Prove2me | solution 2 for OAI.TriangularHilbert.int_intervals_weak
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T04:31:00.914716+00:00
-- url     : https://prove2.me/submissions/1c41e3b0-5e00-4e2d-8ca3-7c339c16fd44

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/IntWeak.lean:L32-L70
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.int_intervals_weak. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Theorems.hex_cd.hex_11.Thm_OAI_TriangularHilbert_finite_disjoint_selection

-- ---- from OAI.Analysis.TriangularHilbert.IntWeak ----
namespace OAI

section
namespace TriangularHilbert
open scoped BigOperators
noncomputable section

lemma mem_intInterval (m n : ℤ) (r : ℕ) :
    m ∈ intInterval n r ↔ n-(r:ℤ) ≤ m ∧ m ≤ n+r := Finset.mem_Icc

lemma center_mem_intInterval (n : ℤ) (r : ℕ) : n ∈ intInterval n r := by
  rw [mem_intInterval]; constructor <;> omega

lemma card_intInterval (n : ℤ) (r : ℕ) : (intInterval n r).card = 2*r+1 := by
  rw [intInterval,Int.card_Icc]
  have he : n+(r:ℤ)+1-(n-r) = ((2*r+1 : ℕ):ℤ) := by push_cast; ring
  rw [he,Int.toNat_natCast]

lemma interval_inter_center {a b : ℤ} {r s : ℕ}
    (hab : ((intInterval a r : Set ℤ) ∩ (intInterval b s : Set ℤ)).Nonempty)
    (hrs : r ≤ s) : a ∈ intInterval b (3*s) := by
  obtain ⟨m,hm,hm'⟩ := hab
  have hm1 := (mem_intInterval m a r).mp hm
  have hm2 := (mem_intInterval m b s).mp hm'
  rw [mem_intInterval]
  constructor <;> push_cast <;> omega

lemma int_intervals_weak (D s : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ m ∈ D, 0 ≤ f m)
    (r : ℤ → ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hav : ∀ n ∈ s, ρ * (2*(r n:ℝ)+1) ≤ ∑ m ∈ D ∩ intInterval n (r n), f m) :
    ρ * (s.card:ℝ) ≤ 3 * ∑ m ∈ D, f m := by
  classical
  obtain ⟨u,hu,hd,hcov⟩ := finite_disjoint_selection s
    (fun n => (intInterval n (r n) : Set ℤ)) (fun n => (r n : ℝ))
    (fun n _ => ⟨n,center_mem_intInterval n (r n)⟩)
  have hcover : s ⊆ u.biUnion (fun n => intInterval n (3*r n)) := by
    intro a ha
    obtain ⟨b,hb,hab,hrs⟩ := hcov a ha
    exact Finset.mem_biUnion.mpr ⟨b,hb,interval_inter_center hab (by exact_mod_cast hrs)⟩
  have hc : (s.card:ℝ) ≤ 3*∑ n ∈ u, (2*(r n:ℝ)+1) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le : (u.biUnion (fun n => intInterval n (3*r n))).card ≤ _)
    have h2 : (∑ n ∈ u, (intInterval n (3*r n)).card) ≤ ∑ n ∈ u, 3*(2*r n+1) := by
      apply Finset.sum_le_sum
      intro n _
      rw [card_intInterval]
      omega
    have h3 : (s.card:ℝ) ≤ (∑ n ∈ u, 3*(2*r n+1):ℕ) := by exact_mod_cast h1.trans h2
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Finset.mul_sum] using h3
  have hdis : (↑u : Set ℤ).PairwiseDisjoint (fun n => D ∩ intInterval n (r n)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro m hm hm'
    exact Set.disjoint_left.mp (hd a ha b hb hab) (Finset.mem_inter.mp hm).2 (Finset.mem_inter.mp hm').2
  have hsubset : u.biUnion (fun n => D ∩ intInterval n (r n)) ⊆ D := by
    intro m hm
    obtain ⟨n,_,hn⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_inter.mp hn).1
  have hsum : (∑ n ∈ u, ∑ m ∈ D ∩ intInterval n (r n), f m) ≤ ∑ m ∈ D, f m := by
    rw [← Finset.sum_biUnion hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun m hm _ => hf m hm)
  calc
    _ ≤ ρ*(3*∑ n ∈ u, (2*(r n:ℝ)+1)) := mul_le_mul_of_nonneg_left hc hρ
    _ = 3*∑ n ∈ u, ρ*(2*(r n:ℝ)+1) := by rw [← Finset.mul_sum]; ring
    _ ≤ 3*∑ n ∈ u, ∑ m ∈ D ∩ intInterval n (r n), f m :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n hn => hav n (hu hn))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
end
end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.TriangularHilbert.int_intervals_weak := @_root_.OAI.TriangularHilbert.int_intervals_weak
