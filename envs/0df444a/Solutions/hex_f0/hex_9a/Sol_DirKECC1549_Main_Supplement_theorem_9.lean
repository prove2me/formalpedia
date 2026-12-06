-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:14:15.539991+00:00
-- url     : https://prove2.me/submissions/35a92907-d5c0-4f29-a2ad-6826d710c0b5

import Mathlib
import Definitions.hex_96.hex_7b.Def_DirKECC1549_Main_Supplement_Undirected
import Theorems.hex_a0.hex_75.Thm_CClosedGraphs_Peeling_moon_moser

set_option autoImplicit false
open Finset DirKECC1549.Main.Supplement
open CClosedGraphs.Peeling
set_option maxHeartbeats 600000
private lemma selfPath {n} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (a : Fin n) (ha : a ∉ X) : UReachAvoid G X a a := ⟨.nil,by simpa using ha⟩
private lemma revPath {n} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {a b : Fin n} (h : UReachAvoid G X a b) : UReachAvoid G X b a := by
  obtain ⟨p,h⟩ := h; exact ⟨p.reverse,by simpa [SimpleGraph.Walk.support_reverse] using h⟩
private lemma joinPath {n} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {a b c : Fin n} (h : UReachAvoid G X a b) (j : UReachAvoid G X b c) : UReachAvoid G X a c := by
  obtain ⟨p,h⟩ := h; obtain ⟨q,j⟩ := j; refine ⟨p.append q,fun w hw => ?_⟩; exact ((SimpleGraph.Walk.mem_support_append_iff _ _).mp hw).elim (h w) (j w)
private def linked {n} (k : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ UKVertexConnected k G x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun X a b t => revPath (h.2 X b a t)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
open Classical in
private noncomputable def parts {n} (k : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) := (kvccFamily k G).filter (· ⊆ B)
private lemma partsMoon {n k} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : ((parts k G B).card : ℝ) ≤ (3:ℝ)^((B.card:ℝ)/3) := by
  classical
  have sub : parts k G B ⊆ maxCliquesIn (linked k G) (B : Set (Fin n)) := by
    intro K hm; obtain ⟨hf,hb⟩ := mem_filter.mp hm; obtain ⟨_,pair,maxi⟩ := (mem_filter.mp hf).2
    apply mem_filter.mpr; refine ⟨mem_univ _,⟨⟨hb,fun u hu v hv ne => ⟨ne,pair u hu v hv⟩⟩,?_⟩⟩
    intro T ht inc
    have e := maxi T inc (by
      intro u hu v hv; by_cases eq : u=v
      · subst v; exact fun X h _ _ => selfPath _ _ _ h
      · exact (ht.2 hu hv eq).2)
    exact e.le
  have bound := moon_moser (linked k G) (B : Set (Fin n)); simp only [Set.ncard_coe_finset] at bound; exact le_trans (by exact_mod_cast card_le_card sub) bound
private lemma cutParts {n k} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (bad : ¬ UPairwiseKVC k G B) : ∃ L R : Finset (Fin n), L.card < B.card ∧ R.card < B.card ∧ L.card + R.card ≤ B.card + (k-1) ∧ parts k G B ⊆ parts k G L ∪ parts k G R := by
  classical
  unfold UPairwiseKVC UKVertexConnected at bad; push_neg at bad; obtain ⟨a,ha,b,hb,X,ax,bx,small,no⟩ := bad
  let reach := UReachAvoid G X a
  let L := B.filter (fun v => v ∈ X ∨ reach v); let R := B.filter (fun v => ¬reach v)
  have ar : reach a := selfPath _ _ _ ax
  have lproper : L ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq => by have h : b ∈ L := eq.symm ▸ hb; exact ((mem_filter.mp h).2).elim bx no⟩
  have rproper : R ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq => by have h : a ∈ R := eq.symm ▸ ha; exact (mem_filter.mp h).2 ar⟩
  have un : L ∪ R = B := by ext v; simp [L,R]; tauto
  have inter : L ∩ R ⊆ X := by intro v h; obtain ⟨l,r⟩ := mem_inter.mp h; exact (mem_filter.mp l).2.resolve_right (mem_filter.mp r).2
  have count := card_union_add_card_inter L R; rw [un] at count; have := card_le_card inter
  refine ⟨L,R,card_lt_card lproper,card_lt_card rproper,by omega,?_⟩
  intro K h; obtain ⟨fam,sub⟩ := mem_filter.mp h; have pair := (mem_filter.mp fam).2.2.1
  by_cases allR : K ⊆ R
  · exact mem_union_right _ (mem_filter.mpr ⟨fam,allR⟩)
  · obtain ⟨v,hv,nr⟩ := Finset.not_subset.mp allR; have rv : reach v := by by_contra neg; exact nr (mem_filter.mpr ⟨sub hv,neg⟩)
    obtain ⟨path,clean⟩ := rv; have vx := clean v path.end_mem_support
    apply mem_union_left; apply mem_filter.mpr; refine ⟨fam,fun w hw => mem_filter.mpr ⟨sub hw,?_⟩⟩; by_cases wx : w ∈ X
    · exact Or.inl wx
    · exact Or.inr (joinPath ⟨path,clean⟩ (pair v hv w hw X vx wx small))

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ((kvccFamily k G).card : ℝ) ≤ C * (n : ℝ) * (3 : ℝ) ^ ((k : ℝ) / 3) ∧
        (kvccTotalSize k G : ℝ) ≤ C * (n : ℝ) * (k : ℝ) * (3 : ℝ) ^ ((k : ℝ) / 3) := by
  classical
  refine ⟨9,by norm_num,?_⟩; intro k hk n G
  let E := (3:ℝ)^((k:ℝ)/3)
  have e1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  let q (b : ℕ) := max 1 (b+1-k)
  let cost (K : Finset (Fin n)) : ℝ := (k:ℝ)+K.card
  have est (B : Finset (Fin n)) : ∑ K ∈ parts k G B, cost K ≤ (q B.card : ℝ) * (9*k*E) := by
    generalize eq : B.card = b
    induction b using Nat.strong_induction_on generalizing B with
    | h b ih =>
      subst b
      have qpos : (1:ℝ) ≤ q B.card := by exact_mod_cast le_max_left 1 (B.card+1-k)
      have boundCost (K) (h : K ∈ parts k G B) : cost K ≤ k+(B.card:ℝ) := by dsimp [cost]; gcongr; exact (mem_filter.mp h).2
      by_cases tiny : B.card ≤ k+1
      · have exponent : (3:ℝ)^((B.card:ℝ)/3) ≤ 3*E := by
          have t : (B.card:ℝ) ≤ k+1 := by exact_mod_cast tiny
          calc _ ≤ (3:ℝ)^((k:ℝ)/3+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
               _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]
        have card := (partsMoon G B (k:=k)).trans exponent
        have cap : (k:ℝ)+B.card ≤ 3*k := by exact_mod_cast (by omega : k+B.card ≤ 3*k)
        calc _ ≤ ∑ _K ∈ parts k G B, (3*(k:ℝ)) := sum_le_sum (fun K h => (boundCost K h).trans cap)
             _ = ((parts k G B).card:ℝ) * (3*k) := by simp
             _ ≤ (3*E)*(3*k) := by gcongr
             _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr qpos) (show 0 ≤ 9*(k:ℝ)*E by positivity)]
      · by_cases good : UPairwiseKVC k G B
        · have sub : parts k G B ⊆ {B} := by intro K h; obtain ⟨fam,sub⟩ := mem_filter.mp h; exact mem_singleton.mpr ((mem_filter.mp fam).2.2.2 B sub good).symm
          have size : B.card ≤ k*q B.card := by
            have big : 1 ≤ B.card+1-k := by omega
            have l := Nat.mul_le_mul_right (B.card+1-k-1) hk; simp only [one_mul] at l
            dsimp [q]; rw [max_eq_right big]
            have form : B.card+1-k=(B.card+1-k-1)+1 := by omega
            rw [form,Nat.mul_add,Nat.mul_one]; omega
          have size' : (B.card:ℝ) ≤ k*(q B.card:ℝ) := by exact_mod_cast size
          calc _ ≤ ∑ K ∈ ({B} : Finset _), cost K := sum_le_sum_of_subset_of_nonneg sub (by intros; dsimp [cost]; positivity)
               _ = k+(B.card:ℝ) := by simp [cost]
               _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr qpos),mul_nonneg (show 0 ≤ (q B.card:ℝ)*k by positivity) (sub_nonneg.mpr e1)]
        · obtain ⟨L,R,hl,hr,hs,sub⟩ := cutParts G B good
          have pot : q L.card+q R.card ≤ q B.card := by dsimp [q]; omega
          have ltEst (A : Finset (Fin n)) (h : A.card < B.card) : ∑ K ∈ parts k G A, cost K ≤ (q A.card:ℝ)*(9*k*E) := by exact ih A.card h A rfl
          have unionBound := Finset.sum_union_inter (s₁:=parts k G L) (s₂:=parts k G R) (f:=cost)
          calc _ ≤ ∑ K ∈ parts k G L ∪ parts k G R, cost K := sum_le_sum_of_subset_of_nonneg sub (by intros; dsimp [cost]; positivity)
               _ ≤ (∑ K ∈ parts k G L, cost K) + ∑ K ∈ parts k G R, cost K := by linarith [show 0 ≤ ∑ K ∈ parts k G L ∩ parts k G R, cost K by apply sum_nonneg; intros; dsimp [cost]; positivity]
               _ ≤ (q L.card:ℝ)*(9*k*E)+(q R.card:ℝ)*(9*k*E) := add_le_add (ltEst L hl) (ltEst R hr)
               _ ≤ _ := by rw [← add_mul]; gcongr; exact_mod_cast pot
  have main := est univ
  have all : parts k G univ = kvccFamily k G := by classical simp [parts]
  rw [all,card_univ,Fintype.card_fin] at main
  by_cases hn : n=0
  · subst n; have empty : kvccFamily k G = ∅ := by apply eq_empty_iff_forall_notMem.mpr; intro K h; obtain ⟨x,_⟩ := (mem_filter.mp h).2.1; exact Fin.elim0 x
    simp [kvccTotalSize,empty]
  · have qp : (q n:ℝ) ≤ n := by exact_mod_cast (by dsimp [q]; omega : q n ≤ n)
    have cap := main.trans (mul_le_mul_of_nonneg_right qp (show 0 ≤ 9*(k:ℝ)*E by positivity))
    simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum] at cap
    change _ ∧ (kvccTotalSize k G : ℝ) ≤ _
    have posk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
    constructor
    · apply le_of_mul_le_mul_right (a:= (k:ℝ)) _ posk; dsimp [E] at cap; nlinarith [show 0 ≤ ((∑ K ∈ kvccFamily k G, K.card : ℕ):ℝ) by positivity]
    · unfold kvccTotalSize; dsimp [E] at cap; nlinarith [show 0 ≤ ((kvccFamily k G).card:ℝ)*k by positivity]
