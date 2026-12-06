-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:13:52.379636+00:00
-- url     : https://prove2.me/submissions/3cf9eb89-f5a2-40ed-98b4-9a954913e37a

import Mathlib
import Definitions.hex_96.hex_7b.Def_DirKECC1549_Main_Supplement_Undirected
import Theorems.hex_c8.hex_86.Thm_DirKECC1549_Main_Supplement_claim_3

set_option autoImplicit false

open Finset
open Finset DirKECC1549.Main.Supplement
private def slot {d n : ℕ} (hd : 0 < d) (v : Fin n) : Fin d := ⟨v.val % d,Nat.mod_lt _ hd⟩
private def place {d n : ℕ} (b : Fin (n/d)) : Fin d ↪ Fin n where
  toFun i := ⟨b.val*d+i.val,by have e := Nat.mul_le_mul_right d (Nat.succ_le_of_lt b.isLt); have l := Nat.div_mul_le_self n d; rw [Nat.succ_mul] at e; omega⟩
  inj' := by intro x y e; apply Fin.ext; have := congrArg Fin.val e; dsimp at this; omega
private lemma index_place {d n : ℕ} (hd : 0 < d) (b : Fin (n/d)) (i : Fin d) : (place b i).val / d = b.val := by change (b.val*d+i.val)/d=b.val; rw [Nat.mul_comm b.val d,Nat.mul_add_div hd,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
private lemma slot_place {d n : ℕ} (hd : 0 < d) (b : Fin (n/d)) (i : Fin d) : slot hd (place b i) = i := by apply Fin.ext; change (b.val*d+i.val)%d=i.val; simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
private lemma place_slot {d n : ℕ} (hd : 0 < d) (b : Fin (n/d)) {v : Fin n} (h : v.val/d=b.val) : place b (slot hd v) = v := by apply Fin.ext; change b.val*d + v.val%d = v.val; rw [← h,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
private def copies {d n : ℕ} (hd : 0 < d) (H : SimpleGraph (Fin d)) : SimpleGraph (Fin n) where
  Adj x y := x.val/d = y.val/d ∧ H.Adj (slot hd x) (slot hd y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => H.irrefl h.2⟩
private def up {d n : ℕ} (hd : 0 < d) (H : SimpleGraph (Fin d)) (b : Fin (n/d)) : H →g copies (n:=n) hd H where
  toFun := place b
  map_rel' h := ⟨by rw [index_place hd,index_place hd],by simpa only [slot_place] using h⟩
private def down {d n : ℕ} (hd : 0 < d) (H : SimpleGraph (Fin d)) : copies (n:=n) hd H →g H where
  toFun := slot hd
  map_rel' h := h.2
private lemma block_walk {d n : ℕ} {hd : 0 < d} {H : SimpleGraph (Fin d)} {x y : Fin n} (p : (copies hd H).Walk x y) : ∀ w ∈ p.support, w.val/d=x.val/d := by
  induction p with
  | nil => simp
  | cons a p ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact rfl; exact (ih w hw).trans a.1.symm
private lemma connect_lift {d n k : ℕ} (hd : 0 < d) (H : SimpleGraph (Fin d)) (b : Fin (n/d)) (x y : Fin d) : UKVertexConnected k (copies hd H) (place b x) (place b y) ↔ UKVertexConnected k H x y := by
  classical
  constructor
  · intro conn X nx ny small
    obtain ⟨p,avoid⟩ := conn (X.map (place b)) (by simpa using nx) (by simpa using ny) (by simpa using small)
    let walk := p.map (down hd H)
    have ok : UReachAvoid H X ((down hd H) (place b x)) ((down hd H) (place b y)) := by
      refine ⟨walk,?_⟩; intro z hz zin; have hz' : z ∈ p.support.map (down hd H) := (p.support_map (down hd H)) ▸ hz; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz'
      apply avoid w hw; apply mem_map.mpr; refine ⟨slot hd w,zin,place_slot hd b ?_⟩; exact (block_walk p w hw).trans (index_place hd b x)
    change UReachAvoid H X (slot hd (place b x)) (slot hd (place b y)) at ok
    simpa only [slot_place] using ok
  · intro conn X nx ny small; let Y := X.preimage (place b) (place b).injective.injOn
    have card : Y.card ≤ X.card := by rw [← card_map (place b)]; apply card_le_card; intro v hv; obtain ⟨w,hw,rfl⟩ := mem_map.mp hv; exact mem_preimage.mp hw
    obtain ⟨p,avoid⟩ := conn Y (fun e => nx (mem_preimage.mp e)) (fun e => ny (mem_preimage.mp e)) (card.trans_lt small)
    refine ⟨p.map (up hd H b),?_⟩; intro z hz zin; have hz' : z ∈ p.support.map (up hd H b) := (p.support_map (up hd H b)) ▸ hz; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz'; exact avoid w hw (mem_preimage.mpr zin)
private lemma copy_component {d n k : ℕ} (hk : 0 < k) (hd : 0 < d) (H : SimpleGraph (Fin d)) (b : Fin (n/d)) {K : Finset (Fin d)} (hK : IsUKVCC k H K) : IsUKVCC k (copies hd H) (K.map (place b)) := by
  classical
  refine ⟨hK.1.map,?_,?_⟩
  · intro u hu v hv; obtain ⟨x,hx,rfl⟩ := mem_map.mp hu; obtain ⟨y,hy,rfl⟩ := mem_map.mp hv; exact (connect_lift hd H b x y).mpr (hK.2.1 x hx y hy)
  · intro B sub pair; let C := B.preimage (place b) (place b).injective.injOn
    have eq : C = K := hK.2.2 C (fun _ h => mem_preimage.mpr (sub (mem_map.mpr ⟨_,h,rfl⟩))) (fun x hx y hy => (connect_lift hd H b x y).mp (pair _ (mem_preimage.mp hx) _ (mem_preimage.mp hy)))
    apply Subset.antisymm _ sub; intro v hv; obtain ⟨x,hx⟩ := hK.1; obtain ⟨p,_⟩ := pair _ (sub (mem_map.mpr ⟨x,hx,rfl⟩)) v hv ∅ (by simp) (by simp) (by simpa using hk)
    have same := (block_walk p v p.end_mem_support).trans (index_place hd b x)
    refine mem_map.mpr ⟨slot hd v,?_,place_slot hd b same⟩; rw [← eq]; apply mem_preimage.mpr; simpa [place_slot hd b same] using hv

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ), 7 ≤ k → ∀ (n : ℕ), k + 2 ≤ n →
        ∃ G : SimpleGraph (Fin n),
          n / (k + 2) * 3 ^ ell k ≤ ((kvccFamily k G).filter (fun K => K.card = ell k + 1)).card ∧
          c * ((n : ℝ) / (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) / 3) ≤ ((kvccFamily k G).card : ℝ) ∧
          c * (n : ℝ) * (3 : ℝ) ^ ((k : ℝ) / 3) ≤ (kvccTotalSize k G : ℝ) := by
  classical
  refine ⟨1/36,by norm_num,?_⟩; intro k hk n hn
  let d := k+2
  have hd : 0 < d := by dsimp [d]; omega
  let G : SimpleGraph (Fin n) := copies hd (Jk k)
  let Z := (kvccFamily k (Jk k)).filter (fun K => K.card = ell k+1)
  let Y := (kvccFamily k G).filter (fun K => K.card = ell k+1)
  let f (p : Fin (n/d) × Finset (Fin d)) := p.2.map (place p.1)
  let domain := (univ : Finset (Fin (n/d))) ×ˢ Z
  have ok (p) (hp : p ∈ domain) : f p ∈ Y := by
    obtain ⟨fam,sz⟩ := mem_filter.mp (mem_product.mp hp).2; obtain ⟨_,kv⟩ := mem_filter.mp fam
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,copy_component (by omega) hd _ _ kv⟩,by simpa [f] using sz⟩
  have inj : Set.InjOn f domain := by
    intro p hp q hq eq; obtain ⟨x,hx⟩ := (mem_filter.mp (mem_filter.mp (mem_product.mp hp).2).1).2.1
    have hmem : place p.1 x ∈ f q := eq ▸ mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,_,ey⟩ := mem_map.mp hmem
    have same : q.1 = p.1 := by apply Fin.ext; rw [← index_place hd q.1 y,← index_place hd p.1 x,ey]
    rcases p with ⟨a,P⟩; rcases q with ⟨b,Q⟩; change b=a at same; subst b; change P.map (place a) = Q.map (place a) at eq; exact Prod.ext rfl (map_injective _ eq)
  have count := card_le_card (show domain.image f ⊆ Y from fun _ h => by obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact ok x hx)
  rw [card_image_of_injOn inj] at count; change (univ ×ˢ Z : Finset (Fin (n/d) × _)).card ≤ Y.card at count; rw [Finset.card_product,card_univ,Fintype.card_fin] at count
  have base : 3^ell k ≤ Z.card := le_trans (Nat.le_mul_of_pos_left _ (by unfold hB ell; omega)) (claim_3 k hk)
  have lower : n/d * 3^ell k ≤ Y.card := (Nat.mul_le_mul_left _ base).trans count
  refine ⟨G,lower,?_,?_⟩
  all_goals
    have quotient : n ≤ 4*(n/d)*k := by
      have pos : 1 ≤ n/d := Nat.div_pos hn hd
      have h := Nat.mod_add_div n d; have rem := Nat.mod_lt n hd; have e : d ≤ 2*k := by dsimp [d]; omega
      have b := Nat.mul_le_mul_right d pos; have a := Nat.mul_le_mul_left (n/d) e; nlinarith
    have hq : (n:ℝ) ≤ 4*(n/d:ℕ)*k := by exact_mod_cast quotient
    have ep : (3:ℝ)^((k:ℝ)/3) ≤ 3*(3:ℝ)^ell k := by
      have l : k ≤ 3*(ell k+1) := by unfold ell; omega
      have l' : (k:ℝ) ≤ 3*((ell k:ℝ)+1) := by exact_mod_cast l
      calc _ ≤ (3:ℝ)^((ell k:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
           _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one,mul_comm]
    have lb : (n/d:ℕ)*(3:ℝ)^ell k ≤ (Y.card:ℝ) := by exact_mod_cast lower
    have kpos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
  · have total : Y.card ≤ (kvccFamily k G).card := card_le_card (filter_subset _ _)
    calc _ ≤ (1/36:ℝ) * (4*(n/d:ℕ)) * (3*(3:ℝ)^ell k) := by gcongr; exact (div_le_iff₀ kpos).mpr hq
         _ ≤ Y.card := by nlinarith [show 0 ≤ (n/d:ℕ)*(3:ℝ)^ell k by positivity]
         _ ≤ _ := by exact_mod_cast total
  · have size : Y.card * (ell k+1) ≤ kvccTotalSize k G := by
      calc _ = ∑ K ∈ Y, K.card := by rw [Finset.sum_congr (s₁:=Y) rfl (fun K h => (mem_filter.mp h).2)]; simp
           _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    have l : (k:ℝ) ≤ 3*((ell k:ℝ)+1) := by exact_mod_cast (by unfold ell; omega : k ≤ 3*(ell k+1))
    calc _ ≤ (1/36:ℝ)*(4*(n/d:ℕ)*k)*(3*(3:ℝ)^ell k) := by gcongr
         _ ≤ (n/d:ℕ)*(3:ℝ)^ell k*((ell k:ℝ)+1) := by nlinarith [mul_nonneg (by positivity : 0 ≤ (n/d:ℕ)*(3:ℝ)^ell k) (sub_nonneg.mpr l)]
         _ ≤ (Y.card:ℝ)*((ell k:ℝ)+1) := by gcongr
         _ ≤ _ := by exact_mod_cast size
