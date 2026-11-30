-- Prove2me | solution 1 for CollectiveTreeExploration.Async.LB.BCR.hard_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:19.449513+00:00
-- url     : https://prove2.me/submissions/311f38e7-6d85-4d04-990a-8039ef099b7d

import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
namespace Adv
theorem E_bind {α β : Type} (c : List Update → Update → ℝ) (g : β → List Update → ℝ)
    (f : α → Adv β) : ∀ (r : Adv α) (H : List Update),
    E c g (r.bind f) H = E c (fun a H' => E c g (f a) H') r H := by
  intro r
  induction r with
  | ret a => intro H; simp [bind, E]
  | emit u r ih => intro H; simp [bind, E, ih]
  | unif n k ih => intro H; simp [bind, E, ih]
theorem E_embed (c : List Update → Update → ℝ) (g : List ℕ → List Update → ℝ) (ℓ : List ℕ)
    (H : List Update) : ∀ (r : Adv (List ℕ)) (h : List Update),
    E c g (embed ℓ r) (H ++ h.map (embedU ℓ)) =
      E (fun h u => c (H ++ h.map (embedU ℓ)) (embedU ℓ u))
        (fun t h => g (ℓ ++ t) (H ++ h.map (embedU ℓ))) r h := by
  intro r
  induction r with
  | ret a => intro h; simp [embed, E]
  | emit u r ih =>
    intro h
    simp only [embed, E]
    rw [← ih (h ++ [u])]
    simp
  | unif n k ih => intro h; simp [embed, E, ih]
theorem E_add {α : Type} (c₁ c₂ : List Update → Update → ℝ) (g₁ g₂ : α → List Update → ℝ) :
    ∀ (r : Adv α) (H : List Update),
    E (fun H u => c₁ H u + c₂ H u) (fun a H => g₁ a H + g₂ a H) r H =
      E c₁ g₁ r H + E c₂ g₂ r H := by
  intro r
  induction r with
  | ret a => intro H; simp [E]
  | emit u r ih => intro H; simp only [E, ih]; ring
  | unif n k ih =>
    intro H; simp only [E, ih, Finset.sum_add_distrib]; ring
theorem E_const {α : Type} (M : ℝ) : ∀ (r : Adv α) (H : List Update),
    E (fun _ _ => 0) (fun _ _ => M) r H = M := by
  intro r
  induction r with
  | ret a => intro H; simp [E]
  | emit u r ih => intro H; simp [E, ih]
  | unif n k ih =>
    intro H; simp only [E, ih]; simp; field_simp
end Adv
theorem pathsum_append (c : List Update → Update → ℝ) :
    ∀ (us vs H : List Update), pathsum c H (us ++ vs) = pathsum c H us + pathsum c (H ++ us) vs := by
  intro us
  induction us with
  | nil => intro vs H; simp [pathsum]
  | cons u us ih => intro vs H; simp [pathsum, ih]; ring
namespace Adv
theorem E_le_of_path_aux {α : Type} (c₁ c₂ : List Update → Update → ℝ)
    (g₁ g₂ : α → List Update → ℝ) :
    ∀ (r : Adv α) (H : List Update) (K₁ K₂ : ℝ),
    (∀ us a, Path r us a →
      K₁ + pathsum c₁ H us + g₁ a (H ++ us) ≤ K₂ + pathsum c₂ H us + g₂ a (H ++ us)) →
      K₁ + E c₁ g₁ r H ≤ K₂ + E c₂ g₂ r H := by
  intro r
  induction r with
  | ret a =>
    intro H K₁ K₂ h
    have := h [] a (Path.ret a)
    simpa [E, pathsum] using this
  | emit u r ih =>
    intro H K₁ K₂ h
    simp only [E]
    have := ih (H ++ [u]) (K₁ + c₁ H u) (K₂ + c₂ H u) (fun us a hp => by
      have := h (u :: us) a (Path.emit u hp)
      simp only [pathsum] at this
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      linarith)
    linarith
  | unif n k ih =>
    intro H K₁ K₂ h
    simp only [E]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : K₁ * ((n : ℝ) + 1) + ∑ i, E c₁ g₁ (k i) H ≤ K₂ * ((n : ℝ) + 1) + ∑ i, E c₂ g₂ (k i) H := by
      have hs : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          K₁ + E c₁ g₁ (k i) H ≤ K₂ + E c₂ g₂ (k i) H :=
        fun i _ => ih i H K₁ K₂ (fun us a hp => h us a (Path.unif i hp))
      have := Finset.sum_le_sum hs
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      push_cast at this
      linarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hi : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn
    have := mul_le_mul_of_nonneg_right this hi.le
    have e1 : (K₁ * ((n : ℝ) + 1) + ∑ i, E c₁ g₁ (k i) H) * ((n : ℝ) + 1)⁻¹ =
        K₁ + (∑ i, E c₁ g₁ (k i) H) * ((n : ℝ) + 1)⁻¹ := by field_simp
    have e2 : (K₂ * ((n : ℝ) + 1) + ∑ i, E c₂ g₂ (k i) H) * ((n : ℝ) + 1)⁻¹ =
        K₂ + (∑ i, E c₂ g₂ (k i) H) * ((n : ℝ) + 1)⁻¹ := by field_simp
    linarith
theorem E_le_of_path {α : Type} (c₁ c₂ : List Update → Update → ℝ) (g₁ g₂ : α → List Update → ℝ)
    (r : Adv α) (H : List Update)
    (h : ∀ us a, Path r us a →
      pathsum c₁ H us + g₁ a (H ++ us) ≤ pathsum c₂ H us + g₂ a (H ++ us)) :
    E c₁ g₁ r H ≤ E c₂ g₂ r H := by
  have := E_le_of_path_aux c₁ c₂ g₁ g₂ r H 0 0 (fun us a hp => by simpa using h us a hp)
  simpa using this
theorem path_bind {α β : Type} (f : α → Adv β) :
    ∀ (r : Adv α) (us : List Update) (b : β), Path (r.bind f) us b →
      ∃ us₁ a us₂, Path r us₁ a ∧ Path (f a) us₂ b ∧ us = us₁ ++ us₂ := by
  intro r
  induction r with
  | ret a =>
    intro us b h
    exact ⟨[], a, us, Path.ret a, by simpa [bind] using h, by simp⟩
  | emit u r ih =>
    intro us b h
    simp only [bind] at h
    cases h with
    | emit _ hp =>
      obtain ⟨us₁, a, us₂, h1, h2, rfl⟩ := ih _ _ hp
      exact ⟨u :: us₁, a, us₂, Path.emit u h1, h2, by simp⟩
  | unif n k ih =>
    intro us b h
    simp only [bind] at h
    cases h with
    | unif i hp =>
      obtain ⟨us₁, a, us₂, h1, h2, rfl⟩ := ih i _ _ hp
      exact ⟨us₁, a, us₂, Path.unif i h1, h2, rfl⟩
theorem path_embed (ℓ : List ℕ) : ∀ (r : Adv (List ℕ)) (us : List Update) (t : List ℕ),
    Path (embed ℓ r) us t → ∃ vs t', Path r vs t' ∧ us = vs.map (embedU ℓ) ∧ t = ℓ ++ t' := by
  intro r
  induction r with
  | ret a =>
    intro us t h
    cases h
    exact ⟨[], a, Path.ret a, rfl, rfl⟩
  | emit u r ih =>
    intro us t h
    cases h with
    | emit _ hp =>
      obtain ⟨vs, t', h1, rfl, rfl⟩ := ih _ _ hp
      exact ⟨u :: vs, t', Path.emit u h1, rfl, rfl⟩
  | unif n k ih =>
    intro us t h
    cases h with
    | unif i hp =>
      obtain ⟨vs, t', h1, rfl, rfl⟩ := ih i _ _ hp
      exact ⟨vs, t', Path.unif i h1, rfl, rfl⟩
theorem exists_path {α : Type} : ∀ r : Adv α, ∃ us a, Path r us a := by
  intro r
  induction r with
  | ret a => exact ⟨[], a, Path.ret a⟩
  | emit u r ih => obtain ⟨us, a, h⟩ := ih; exact ⟨u :: us, a, Path.emit u h⟩
  | unif n k ih => obtain ⟨us, a, h⟩ := ih 0; exact ⟨us, a, Path.unif 0 h⟩
end Adv
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem layer_nil : layer [] = {[]} := rfl
theorem layer_snoc (h : List Update) (u : Update) : layer (h ++ [u]) = applyUpdate (layer h) u := by
  simp [layer, List.foldl_append]
theorem wf_nil : WellFormed [] := by
  intro p u hp
  have := hp.length_le
  simp at this
theorem wf_snoc (h : List Update) (u : Update) :
    WellFormed (h ++ [u]) ↔ WellFormed h ∧ u.1 ∈ layer h ∧ (layer (h ++ [u])).Nonempty := by
  constructor
  · intro hw
    refine ⟨fun p v hp => hw p v (hp.trans (List.prefix_append _ _)), ?_⟩
    exact hw h u (List.prefix_refl _)
  · rintro ⟨hw, h1, h2⟩ p v hp
    rcases List.prefix_concat_iff.mp hp with e | hp'
    · have := List.append_inj' e rfl
      obtain ⟨rfl, e2⟩ := this
      simp at e2; subst e2; exact ⟨h1, h2⟩
    · exact hw p v hp'
theorem width_nil (w : ℕ) (hw : 1 ≤ w) : HasWidth w [] := by
  intro p hp
  have : p = [] := List.prefix_nil.mp hp
  subst this; simpa [layer_nil] using hw
theorem width_snoc (w : ℕ) (h : List Update) (u : Update) :
    HasWidth w (h ++ [u]) ↔ HasWidth w h ∧ (layer (h ++ [u])).card ≤ w := by
  constructor
  · intro hw
    exact ⟨fun p hp => hw p (hp.trans (List.prefix_append _ _)), hw _ (List.prefix_refl _)⟩
  · rintro ⟨hw, h1⟩ p hp
    rcases List.prefix_concat_iff.mp hp with e | hp'
    · rw [e]; exact h1
    · exact hw p hp'
theorem wf_of_prefix {h p : List Update} (hw : WellFormed h) (hp : p <+: h) : WellFormed p :=
  fun q v hq => hw q v (hq.trans hp)
theorem width_of_prefix {w : ℕ} {h p : List Update} (hw : HasWidth w h) (hp : p <+: h) :
    HasWidth w p :=
  fun q hq => hw q (hq.trans hp)
def AC (L : Finset (List ℕ)) : Prop := ∀ u ∈ L, ∀ v ∈ L, u <+: v → u = v
theorem mem_applyUpdate (L : Finset (List ℕ)) (u : Update) (v : List ℕ) :
    v ∈ applyUpdate L u ↔ (v ≠ u.1 ∧ v ∈ L) ∨ ∃ i < u.2, v = u.1 ++ [i] := by
  simp only [applyUpdate, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩
theorem AC_applyUpdate (L : Finset (List ℕ)) (u : Update) (hL : AC L) (hu : u.1 ∈ L) :
    AC (applyUpdate L u) := by
  intro a ha b hb hab
  rw [mem_applyUpdate] at ha hb
  rcases ha with ⟨ha1, ha2⟩ | ⟨i, hi, rfl⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨j, hj, rfl⟩
  · exact hL a ha2 b hb2 hab
  · 
    exfalso
    rcases List.prefix_concat_iff.mp hab with e | h'
    · 
      have := hL u.1 hu a ha2 (by rw [e]; exact List.prefix_append _ _)
      rw [e] at this; simpa using congrArg List.length this
    · exact ha1 (hL a ha2 u.1 hu h')
  · exfalso
    have : u.1 <+: b := (List.prefix_append _ _).trans hab
    have := hL u.1 hu b hb2 this
    apply hb1; exact this.symm
  · have h1 := hab.length_le
    simp at h1
    have := hab.eq_of_length (by simp)
    exact this
theorem AC_layer : ∀ h : List Update, WellFormed h → AC (layer h) := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _ a ha b hb _; simp [layer_nil] at ha hb; rw [ha, hb]
  | append_singleton h u ih =>
    intro hw
    rw [wf_snoc] at hw
    rw [layer_snoc]
    exact AC_applyUpdate _ _ (ih hw.1) hw.2.1
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem mem_ancestors (S : Finset (List ℕ)) (u : List ℕ) :
    u ∈ ancestors S ↔ ∃ v ∈ S, u <+: v := by
  simp [ancestors, List.mem_inits]
theorem transport_ge_node (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) (u : List ℕ)
    (hu : u ∈ ancestors S) : |nodeMass S μ u - nodeMass S ν u| ≤ transport S μ ν := by
  unfold transport
  exact Finset.single_le_sum (f := fun u => |nodeMass S μ u - nodeMass S ν u|)
    (fun _ _ => abs_nonneg _) hu
theorem transport_nonneg (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) : 0 ≤ transport S μ ν := by
  unfold transport; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
def chainList (ℓ : List ℕ) (n : ℕ) : List Update :=
  (List.range n).map (fun i => (ℓ ++ List.replicate i 0, 1))
theorem chainList_succ (ℓ : List ℕ) (n : ℕ) :
    chainList ℓ (n + 1) = chainList ℓ n ++ [(ℓ ++ List.replicate n 0, 1)] := by
  simp [chainList, List.range_succ]
theorem chainList_succ' (ℓ : List ℕ) (n : ℕ) :
    chainList ℓ (n + 1) = (ℓ, 1) :: chainList (ℓ ++ [0]) n := by
  simp only [chainList, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def, List.replicate_succ]
theorem path_chain : ∀ (n : ℕ) (ℓ : List ℕ) (us : List Update) (t : List ℕ),
    Adv.Path (chain ℓ n) us t → us = chainList ℓ n ∧ t = ℓ ++ List.replicate n 0 := by
  intro n
  induction n with
  | zero =>
    intro ℓ us t h
    simp only [chain] at h
    cases h; simp [chainList]
  | succ n ih =>
    intro ℓ us t h
    simp only [chain] at h
    cases h with
    | emit _ hp =>
      obtain ⟨rfl, rfl⟩ := ih _ _ _ hp
      refine ⟨(chainList_succ' ℓ n).symm, ?_⟩
      simp [List.replicate_succ]
theorem chain_path_exists (n : ℕ) : ∀ ℓ : List ℕ,
    Adv.Path (chain ℓ n) (chainList ℓ n) (ℓ ++ List.replicate n 0) := by
  induction n with
  | zero => intro ℓ; simpa [chain, chainList] using Adv.Path.ret ℓ
  | succ n ih =>
    intro ℓ
    rw [chainList_succ']
    simp only [chain]
    have := Adv.Path.emit (ℓ, 1) (ih (ℓ ++ [0]))
    simpa [List.replicate_succ] using this
theorem layer_chain (H : List Update) (ℓ : List ℕ) (hAC : AC (layer H)) (hℓ : ℓ ∈ layer H) :
    ∀ n, layer (H ++ chainList ℓ n) = insert (ℓ ++ List.replicate n 0) ((layer H).erase ℓ) := by
  intro n
  induction n with
  | zero =>
    simp [chainList]
    rw [Finset.insert_erase hℓ]
  | succ n ih =>
    rw [chainList_succ, ← List.append_assoc, layer_snoc, ih]
    ext v
    rw [mem_applyUpdate]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]
    constructor
    · rintro (⟨h1, h2 | ⟨h3, h4⟩⟩ | ⟨i, hi, rfl⟩)
      · exact absurd h2 h1
      · exact Or.inr ⟨h3, h4⟩
      · left; simp at hi; subst hi; simp [List.replicate_succ']
    · rintro (rfl | ⟨h3, h4⟩)
      · right; exact ⟨0, by simp, by simp [List.replicate_succ']⟩
      · left
        refine ⟨?_, Or.inr ⟨h3, h4⟩⟩
        intro e
        apply h3
        exact (hAC ℓ hℓ v h4 (by rw [e]; exact List.prefix_append _ _)).symm
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem layer_chain0 (n : ℕ) : layer (chainList [] n) = {List.replicate n 0} := by
  have := layer_chain [] [] (AC_layer [] wf_nil) (by simp [layer_nil]) n
  simpa [layer_nil] using this
theorem chainList_prefix (n : ℕ) (p : List Update) (hp : p <+: chainList [] n) :
    ∃ i ≤ n, p = chainList [] i := by
  refine ⟨p.length, ?_, ?_⟩
  · have := hp.length_le; simpa [chainList] using this
  · rw [List.prefix_iff_eq_take.mp hp]
    simp only [chainList, ← List.map_take, List.take_range]
    have : min p.length n = p.length := by
      have := hp.length_le; simp [chainList] at this; omega
    rw [this]
    simp
theorem wf_chain0 : ∀ n, WellFormed (chainList [] n) := by
  intro n
  induction n with
  | zero => simpa [chainList] using wf_nil
  | succ n ih =>
    rw [chainList_succ, wf_snoc]
    refine ⟨ih, by simp [layer_chain0], ?_⟩
    rw [← chainList_succ, layer_chain0]; simp
theorem width_chain0 : ∀ n, HasWidth 1 (chainList [] n) := by
  intro n p hp
  obtain ⟨i, -, rfl⟩ := chainList_prefix n p hp
  simp [layer_chain0]
theorem good_gen1 (s : ℕ) : Good 1 (s * 1) (gen1 s) := by
  intro us t hp
  obtain ⟨rfl, rfl⟩ := path_chain s [] us t hp
  refine ⟨wf_chain0 s, width_chain0 s, by simp [layer_chain0], by simp, ?_⟩
  intro p hp v hv
  obtain ⟨i, hi, rfl⟩ := chainList_prefix s p hp
  rw [layer_chain0] at hv
  simp at hv; subst hv; simpa using hi
theorem chain_step_ge (P : ℝ) (y : FracAlg) (hy : SubFeas 1 y) (i : ℕ) :
    tau y (chainList [] (i + 1)) ≤
      scost P y (chainList [] i) (List.replicate i 0, 1) - P * |tau y (chainList [] (i + 1)) - tau y (chainList [] i)| := by
  have hpre : chainList [] i ++ [(List.replicate i 0, 1)] = chainList [] (i + 1) := by
    rw [chainList_succ]; simp
  unfold scost
  rw [hpre]
  simp only [add_sub_cancel_right]
  set S := layer (chainList [] i) ∪ layer (chainList [] (i + 1))
  set v := List.replicate (i + 1) 0
  have hv : v ∈ ancestors S := by
    rw [mem_ancestors]; exact ⟨v, by simp [S, layer_chain0, v], List.prefix_refl _⟩
  have h1 := transport_ge_node S (y (chainList [] i)) (y (chainList [] (i + 1))) v hv
  have hS : S = {List.replicate i 0, v} := by
    simp only [S, layer_chain0, v]; rfl
  have hy0 := hy (chainList [] i) (wf_chain0 i) (width_chain0 i)
  have hy1 := hy (chainList [] (i + 1)) (wf_chain0 (i + 1)) (width_chain0 (i + 1))
  have hne : List.replicate i 0 ≠ v := by
    intro e; have := congrArg List.length e; simp [v] at this
  have hnp : ¬ v <+: List.replicate i 0 := by
    intro h; have := h.length_le; simp [v] at this
  have n0 : nodeMass S (y (chainList [] i)) v = 0 := by
    unfold nodeMass; rw [hS, Finset.sum_pair hne]
    simp only [hnp, if_false, List.prefix_refl, if_true, zero_add]
    exact hy0.2.1 v (by simp [layer_chain0, hne.symm])
  have n1 : nodeMass S (y (chainList [] (i + 1))) v = tau y (chainList [] (i + 1)) := by
    unfold nodeMass tau; rw [hS, Finset.sum_pair hne, layer_chain0]
    simp [hnp, v]
  rw [n0, n1] at h1
  have : 0 ≤ tau y (chainList [] (i + 1)) := by
    unfold tau; exact Finset.sum_nonneg (fun x _ => hy1.1 x)
  rw [zero_sub, abs_neg, abs_of_nonneg this] at h1
  exact h1
theorem chain_value (P : ℝ) (y : FracAlg) (hy : SubFeas 1 y) (s : ℕ) (hP : (s : ℝ) ≤ P) :
    ∀ k i, i + k = s →
      (k : ℝ) * tau y (chainList [] i) ≤
        Adv.E (scost P y) (fun _ _ => 0) (chain (List.replicate i 0) k) (chainList [] i) := by
  intro k
  induction k with
  | zero => intro i _; simp [chain, Adv.E]
  | succ k ih =>
    intro i hik
    simp only [chain, Adv.E]
    have hpre : chainList [] i ++ [(List.replicate i 0, 1)] = chainList [] (i + 1) := by
      rw [chainList_succ]; simp
    rw [hpre]
    have h2 := ih (i + 1) (by omega)
    rw [show List.replicate i 0 ++ [0] = List.replicate (i + 1) 0 by
      simp [List.replicate_succ']]
    have h1 := chain_step_ge P y hy i
    have hk : ((k : ℝ) + 1) ≤ P := by
      have : (k + 1 : ℝ) ≤ s := by exact_mod_cast (by omega : k + 1 ≤ s)
      linarith
    have habs := le_abs_self (tau y (chainList [] (i + 1)) - tau y (chainList [] i))
    have habs2 := neg_abs_le (tau y (chainList [] (i + 1)) - tau y (chainList [] i))
    have hab0 := abs_nonneg (tau y (chainList [] (i + 1)) - tau y (chainList [] i))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk hab0]
theorem hard_one' : Hard 1 1 1 gen1 := by
  intro s hs
  refine ⟨good_gen1 s, ?_⟩
  intro y hy
  have := chain_value (1 * ((s * 1 : ℕ) : ℝ)) y hy s (by simp) s 0 (by omega)
  simp only [chainList, List.range_zero, List.map_nil, List.replicate_zero] at this
  simpa [gen1] using this
end CollectiveTreeExploration.Async.LB.BCR


open CollectiveTreeExploration.Async.LB.BCR in
theorem solution : Hard 1 1 1 gen1 := hard_one'
