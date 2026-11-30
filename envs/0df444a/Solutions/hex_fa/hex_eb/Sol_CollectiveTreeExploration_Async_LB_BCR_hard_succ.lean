-- Prove2me | solution 1 for CollectiveTreeExploration.Async.LB.BCR.hard_succ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:02.217509+00:00
-- url     : https://prove2.me/submissions/af7ee950-c845-4653-b2de-0d66422d9e38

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
theorem not_prefix_of_AC {L : Finset (List ℕ)} (hAC : AC L) {ℓ v : List ℕ} (hℓ : ℓ ∈ L)
    (hv : v ∈ L.erase ℓ) : ¬ ℓ <+: v := by
  intro h
  rw [Finset.mem_erase] at hv
  exact hv.1 (hAC ℓ hℓ v hv.2 h).symm
theorem map_embed_snoc (ℓ : List ℕ) (H h : List Update) (u : Update) :
    H ++ (h ++ [u]).map (Adv.embedU ℓ) = (H ++ h.map (Adv.embedU ℓ)) ++ [Adv.embedU ℓ u] := by
  simp
theorem layer_embed (H : List Update) (ℓ : List ℕ) (hAC : AC (layer H)) (hℓ : ℓ ∈ layer H) :
    ∀ h : List Update,
      layer (H ++ h.map (Adv.embedU ℓ)) = (layer H).erase ℓ ∪ (layer h).image (ℓ ++ ·) := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.append_nil, layer_nil, Finset.image_singleton, List.append_nil]
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hℓ]
  | append_singleton h u ih =>
    rw [map_embed_snoc, layer_snoc, ih, layer_snoc]
    ext v
    simp only [mem_applyUpdate, Adv.embedU, Finset.mem_union, Finset.mem_image]
    have hX : ∀ x ∈ (layer H).erase ℓ, ¬ ℓ <+: x := fun x hx => not_prefix_of_AC hAC hℓ hx
    constructor
    · rintro (⟨h1, h2 | ⟨b, hb, rfl⟩⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl h2
      · right
        refine ⟨b, Or.inl ⟨fun e => h1 (by rw [e]), hb⟩, rfl⟩
      · right
        exact ⟨u.1 ++ [i], Or.inr ⟨i, hi, rfl⟩, by simp⟩
    · rintro (h2 | ⟨b, (⟨hb1, hb2⟩ | ⟨i, hi, rfl⟩), rfl⟩)
      · left
        refine ⟨fun e => hX v h2 (by rw [e]; exact List.prefix_append _ _), Or.inl h2⟩
      · left
        exact ⟨fun e => hb1 (List.append_cancel_left e), Or.inr ⟨b, hb2, rfl⟩⟩
      · right; exact ⟨i, hi, by simp⟩
theorem wf_embed (H : List Update) (ℓ : List ℕ) (hH : WellFormed H) (hℓ : ℓ ∈ layer H) :
    ∀ h : List Update, WellFormed h → WellFormed (H ++ h.map (Adv.embedU ℓ)) := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simpa using hH
  | append_singleton h u ih =>
    intro hw
    rw [wf_snoc] at hw
    rw [map_embed_snoc, wf_snoc]
    have hAC := AC_layer H hH
    refine ⟨ih hw.1, ?_, ?_⟩
    · rw [layer_embed H ℓ hAC hℓ]
      simp only [Adv.embedU, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨u.1, hw.2.1, rfl⟩
    · rw [← map_embed_snoc, layer_embed H ℓ hAC hℓ]
      obtain ⟨x, hx⟩ := hw.2.2
      exact ⟨ℓ ++ x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
theorem card_layer_embed (H : List Update) (ℓ : List ℕ) (hAC : AC (layer H)) (hℓ : ℓ ∈ layer H)
    (h : List Update) :
    (layer (H ++ h.map (Adv.embedU ℓ))).card ≤ ((layer H).card - 1) + (layer h).card := by
  rw [layer_embed H ℓ hAC hℓ]
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_erase_of_mem hℓ]
  exact Nat.add_le_add_left Finset.card_image_le _
theorem width_embed (W w : ℕ) (H : List Update) (ℓ : List ℕ) (hH : WellFormed H)
    (hWH : HasWidth W H) (hℓ : ℓ ∈ layer H) (hk : (layer H).card - 1 + w ≤ W) :
    ∀ h : List Update, HasWidth w h → HasWidth W (H ++ h.map (Adv.embedU ℓ)) := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simpa using hWH
  | append_singleton h u ih =>
    intro hw
    rw [width_snoc] at hw
    rw [map_embed_snoc, width_snoc]
    refine ⟨ih hw.1, ?_⟩
    rw [← map_embed_snoc]
    exact (card_layer_embed H ℓ (AC_layer H hH) hℓ _).trans (by omega)
theorem layer_embed_end (H : List Update) (ℓ : List ℕ) (hH : WellFormed H) (hℓ : ℓ ∈ layer H)
    (vs : List Update) (t : List ℕ) (hl : layer vs = {t}) :
    layer (H ++ vs.map (Adv.embedU ℓ)) = insert (ℓ ++ t) ((layer H).erase ℓ) := by
  rw [layer_embed H ℓ (AC_layer H hH) hℓ, hl]
  rw [Finset.image_singleton, Finset.union_comm, ← Finset.insert_eq]
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem take_injOn (ℓ : List ℕ) : Set.InjOn (fun i => ℓ.take i) (Set.Iic ℓ.length) := by
  intro i hi j hj e
  simp only [Set.mem_Iic] at hi hj
  have := congrArg List.length e
  simp only [List.length_take] at this
  omega
theorem take_prefix_take {ℓ : List ℕ} {i j : ℕ} (h : i ≤ j) : ℓ.take i <+: ℓ.take j := by
  rw [List.prefix_iff_eq_take]
  simp [List.take_take]
  omega
theorem prefix_take_of_prefix {u ℓ : List ℕ} (h : u <+: ℓ) : u = ℓ.take u.length :=
  List.prefix_iff_eq_take.mp h
theorem nodeMass_union_image (O S : Finset (List ℕ)) (ℓ : List ℕ) (μ : List ℕ → ℝ)
    (hO : ∀ x ∈ O, ¬ ℓ <+: x) (u : List ℕ) :
    nodeMass (O ∪ S.image (ℓ ++ ·)) μ u =
      nodeMass O μ u + ∑ b ∈ S, if u <+: ℓ ++ b then μ (ℓ ++ b) else 0 := by
  unfold nodeMass
  rw [Finset.sum_union, Finset.sum_image]
  · intro a _ b _ e; exact List.append_cancel_left e
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx'
    obtain ⟨b, -, rfl⟩ := hx'
    exact hO _ hx (List.prefix_append _ _)
theorem transport_decomp (O S : Finset (List ℕ)) (ℓ : List ℕ) (μ ν : List ℕ → ℝ)
    (hS : S.Nonempty)
    (hO : ∀ x ∈ O, ¬ ℓ <+: x)
    (hOℓ : ∀ x ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → ¬ u <+: ℓ)
    (hOO : ∀ x ∈ O, ∀ x' ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → u <+: x' → x = x') :
    transport S (fun a => μ (ℓ ++ a)) (fun a => ν (ℓ ++ a)) +
      ((ℓ.length - 1 : ℕ) : ℝ) * |∑ a ∈ S, μ (ℓ ++ a) - ∑ a ∈ S, ν (ℓ ++ a)| +
      ∑ x ∈ O, (x.length : ℝ) * |μ x - ν x| ≤
    transport (O ∪ S.image (ℓ ++ ·)) μ ν := by
  set Sx := O ∪ S.image (ℓ ++ ·)
  set f : List ℕ → ℝ := fun u => |nodeMass Sx μ u - nodeMass Sx ν u|
  set T1 := (ancestors S).image (ℓ ++ ·)
  set T2 := (Finset.Ioo 0 ℓ.length).image (fun i => ℓ.take i)
  set T3 := O.biUnion (fun x => (Finset.Icc 1 x.length).image (fun i => x.take i))
  have hf0 : ∀ u, 0 ≤ f u := fun u => abs_nonneg _
  have hT1 : ∀ u ∈ T1, ∃ a ∈ ancestors S, u = ℓ ++ a := by
    intro u hu; rw [Finset.mem_image] at hu; obtain ⟨a, ha, rfl⟩ := hu; exact ⟨a, ha, rfl⟩
  have hT2 : ∀ u ∈ T2, u ≠ [] ∧ u <+: ℓ ∧ u.length < ℓ.length := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    rw [Finset.mem_Ioo] at hi
    refine ⟨?_, List.take_prefix _ _, by simp; omega⟩
    intro e; rw [List.take_eq_nil_iff] at e
    rcases e with e | e
    · omega
    · simp [e] at hi; try omega
  have hT3 : ∀ u ∈ T3, ∃ x ∈ O, u ≠ [] ∧ u <+: x := by
    intro u hu
    simp only [T3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hu
    obtain ⟨x, hx, i, hi, rfl⟩ := hu
    refine ⟨x, hx, ?_, List.take_prefix _ _⟩
    intro e; rw [List.take_eq_nil_iff] at e
    rcases e with e | e
    · omega
    · simp [e] at hi; try omega
  have d12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨a, -, rfl⟩ := hT1 u h1
    have := (hT2 _ h2).2.2; simp at this
  have d13 : Disjoint (T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    obtain ⟨x, hx, hu0, hux⟩ := hT3 u h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨a, -, rfl⟩ := hT1 u h1
      exact hO x hx ((List.prefix_append _ _).trans hux)
    · exact hOℓ x hx u hu0 hux (hT2 u h2).2.1
  obtain ⟨s0, hs0⟩ := hS
  have hsub : T1 ∪ T2 ∪ T3 ⊆ ancestors Sx := by
    intro u hu
    rw [mem_ancestors]
    rcases Finset.mem_union.mp hu with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := hT1 u h1
        rw [mem_ancestors] at ha
        obtain ⟨b, hb, hab⟩ := ha
        exact ⟨ℓ ++ b, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb),
          (List.prefix_append_right_inj ℓ).mpr hab⟩
      · exact ⟨ℓ ++ s0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs0),
          (hT2 u h2).2.1.trans (List.prefix_append _ _)⟩
    · obtain ⟨x, hx, -, hux⟩ := hT3 u h3
      exact ⟨x, Finset.mem_union_left _ hx, hux⟩
  have hmain : ∑ u ∈ T1 ∪ T2 ∪ T3, f u ≤ transport Sx μ ν :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hf0 u)
  rw [Finset.sum_union d13, Finset.sum_union d12] at hmain
  have e1 : ∑ u ∈ T1, f u = transport S (fun a => μ (ℓ ++ a)) (fun a => ν (ℓ ++ a)) := by
    rw [Finset.sum_image (fun a _ b _ e => List.append_cancel_left e)]
    unfold transport
    apply Finset.sum_congr rfl
    intro a _
    simp only [f, Sx, nodeMass_union_image O S ℓ _ hO]
    have hz : ∀ ρ : List ℕ → ℝ, nodeMass O ρ (ℓ ++ a) = 0 := by
      intro ρ; unfold nodeMass
      apply Finset.sum_eq_zero
      intro x hx
      rw [if_neg]
      exact fun h => hO x hx ((List.prefix_append _ _).trans h)
    rw [hz, hz]
    simp only [zero_add, List.prefix_append_right_inj]
    rfl
  have e2 : ∑ u ∈ T2, f u =
      ((ℓ.length - 1 : ℕ) : ℝ) * |∑ a ∈ S, μ (ℓ ++ a) - ∑ a ∈ S, ν (ℓ ++ a)| := by
    have hval : ∀ u ∈ T2, f u = |∑ a ∈ S, μ (ℓ ++ a) - ∑ a ∈ S, ν (ℓ ++ a)| := by
      intro u hu
      obtain ⟨hu0, hul, -⟩ := hT2 u hu
      simp only [f, Sx, nodeMass_union_image O S ℓ _ hO]
      have hz : ∀ ρ : List ℕ → ℝ, nodeMass O ρ u = 0 := by
        intro ρ; unfold nodeMass
        apply Finset.sum_eq_zero
        intro x hx
        rw [if_neg]
        exact fun h => hOℓ x hx u hu0 h hul
      rw [hz, hz]
      have : ∀ b, u <+: ℓ ++ b := fun b => hul.trans (List.prefix_append _ _)
      simp [this]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj e
      exact take_injOn ℓ (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) e
  have e3 : ∑ u ∈ T3, f u = ∑ x ∈ O, (x.length : ℝ) * |μ x - ν x| := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro x hx
      have hval : ∀ u ∈ (Finset.Icc 1 x.length).image (fun i => x.take i), f u = |μ x - ν x| := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        rw [Finset.mem_Icc] at hi
        have hu0 : x.take i ≠ [] := by
          intro e; rw [List.take_eq_nil_iff] at e
          rcases e with e | e
          · omega
          · simp [e] at hi; try omega
        have hux : x.take i <+: x := List.take_prefix _ _
        simp only [f, Sx, nodeMass_union_image O S ℓ _ hO]
        have hOm : ∀ ρ : List ℕ → ℝ, nodeMass O ρ (x.take i) = ρ x := by
          intro ρ; unfold nodeMass
          rw [Finset.sum_eq_single x]
          · simp [hux]
          · intro x' hx' hne
            rw [if_neg]; exact fun h => hne (hOO x hx x' hx' _ hu0 hux h).symm
          · intro h; exact absurd hx h
        have hz : ∀ ρ : List ℕ → ℝ, (∑ b ∈ S, if x.take i <+: ℓ ++ b then ρ (ℓ ++ b) else 0) = 0 := by
          intro ρ
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg]
          intro h
          rcases List.prefix_or_prefix_of_prefix h (List.prefix_append ℓ b) with h' | h'
          · exact hOℓ x hx _ hu0 hux h'
          · exact hO x hx (h'.trans hux)
        rw [hOm, hOm, hz, hz]; simp
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj e
        exact take_injOn x (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) e
    · intro x hx x' hx' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [Finset.mem_coe] at hx hx'
      rw [Finset.mem_image] at h1 h2
      obtain ⟨i, hi, rfl⟩ := h1
      obtain ⟨j, hj, e⟩ := h2
      rw [Finset.mem_Icc] at hi hj
      apply hne
      apply hOO x hx x' hx' (x.take i)
      · intro e'; rw [List.take_eq_nil_iff] at e'
        rcases e' with e' | e'
        · omega
        · simp [e'] at hi; try omega
      · exact List.take_prefix _ _
      · rw [← e]; exact List.take_prefix _ _
  rw [e1, e2, e3] at hmain
  linarith
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
noncomputable def restr (Y : FracAlg) (H : List Update) (ℓ : List ℕ) : FracAlg :=
  fun h a => Y (H ++ h.map (Adv.embedU ℓ)) (ℓ ++ a)
theorem sum_subset_support (L S : Finset (List ℕ)) (f : List ℕ → ℝ) (hLS : L ⊆ S)
    (hf : ∀ v, v ∉ L → f v = 0) : ∑ v ∈ S, f v = ∑ v ∈ L, f v :=
  (Finset.sum_subset hLS (fun v _ hv => hf v hv)).symm
theorem window_core (w : ℕ) (Y : FracAlg) (hY : SubFeas (w + 1) Y)
    (H : List Update) (hH : WellFormed H) (hWH : HasWidth (w + 1) H)
    (ℓ : List ℕ) (O : Finset (List ℕ)) (hlay : layer H = insert ℓ O) (hℓO : ℓ ∉ O)
    (hOc : O.card ≤ 1)
    (hOℓ : ∀ x ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → ¬ u <+: ℓ)
    (hOO : ∀ x ∈ O, ∀ x' ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → u <+: x' → x = x') :
    SubFeas w (restr Y H ℓ) ∧
    (∀ (Pin Pout A : ℝ) (β : List ℕ → ℝ), Pin ≤ ((ℓ.length - 1 : ℕ) : ℝ) → 0 ≤ A → A ≤ Pout →
      (∀ x ∈ O, 0 ≤ β x ∧ β x ≤ x.length) →
      ∀ p u, WellFormed (p ++ [u]) → HasWidth w (p ++ [u]) →
        scost Pin (restr Y H ℓ) p u +
          (A * tau Y (H ++ p.map (Adv.embedU ℓ)) + ∑ x ∈ O, β x * Y (H ++ p.map (Adv.embedU ℓ)) x) -
          (A * tau Y (H ++ (p ++ [u]).map (Adv.embedU ℓ)) +
            ∑ x ∈ O, β x * Y (H ++ (p ++ [u]).map (Adv.embedU ℓ)) x) ≤
        scost Pout Y (H ++ p.map (Adv.embedU ℓ)) (Adv.embedU ℓ u)) := by
  have hAC := AC_layer H hH
  have hℓ : ℓ ∈ layer H := by rw [hlay]; exact Finset.mem_insert_self _ _
  have herase : (layer H).erase ℓ = O := by rw [hlay, Finset.erase_insert hℓO]
  have hO : ∀ x ∈ O, ¬ ℓ <+: x := by
    intro x hx; apply not_prefix_of_AC hAC hℓ; rw [herase]; exact hx
  have hk : (layer H).card - 1 + w ≤ w + 1 := by
    rw [hlay, Finset.card_insert_of_notMem hℓO]; omega
  have hlayp : ∀ p, layer (H ++ p.map (Adv.embedU ℓ)) = O ∪ (layer p).image (ℓ ++ ·) := by
    intro p; rw [layer_embed H ℓ hAC hℓ, herase]
  have hsub : SubFeas w (restr Y H ℓ) := by
    intro h hw hwi
    have hw' := wf_embed H ℓ hH hℓ h hw
    have hwi' := width_embed (w + 1) w H ℓ hH hWH hℓ hk h hwi
    obtain ⟨h1, h2, h3⟩ := hY _ hw' hwi'
    refine ⟨fun v => h1 _, ?_, ?_⟩
    · intro a ha
      apply h2
      rw [hlayp, Finset.mem_union, Finset.mem_image, not_or]
      refine ⟨fun hx => hO _ hx (List.prefix_append _ _), ?_⟩
      rintro ⟨b, hb, e⟩
      exact ha (List.append_cancel_left e ▸ hb)
    · unfold tau at h3 ⊢
      refine le_trans ?_ h3
      rw [hlayp]
      rw [Finset.sum_union]
      · rw [Finset.sum_image (fun a _ b _ e => List.append_cancel_left e)]
        have : 0 ≤ ∑ x ∈ O, Y (H ++ h.map (Adv.embedU ℓ)) x :=
          Finset.sum_nonneg (fun x _ => h1 x)
        simp only [restr]; linarith
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_image] at hx'
        obtain ⟨b, -, rfl⟩ := hx'
        exact hO _ hx (List.prefix_append _ _)
  refine ⟨hsub, ?_⟩
  intro Pin Pout A β hPin hA hAP hβ p u hwpu hwipu
  have hwp : WellFormed p := wf_of_prefix hwpu (List.prefix_append _ _)
  have hwip : HasWidth w p := width_of_prefix hwipu (List.prefix_append _ _)
  set Hp := H ++ p.map (Adv.embedU ℓ)
  set Hq := H ++ (p ++ [u]).map (Adv.embedU ℓ)
  have hHq : Hp ++ [Adv.embedU ℓ u] = Hq := by simp [Hp, Hq]
  set S := layer p ∪ layer (p ++ [u])
  have hSn : S.Nonempty := by
    obtain ⟨x, hx⟩ := ((wf_snoc p u).mp hwpu).2.2
    exact ⟨x, Finset.mem_union_right _ hx⟩
  have hunion : layer Hp ∪ layer Hq = O ∪ S.image (ℓ ++ ·) := by
    simp only [Hp, Hq, hlayp, S, Finset.image_union]
    ext v; simp only [Finset.mem_union]; tauto
  have hdec := transport_decomp O S ℓ (Y Hp) (Y Hq) hSn hO hOℓ hOO
  have hy := hsub p hwp hwip
  have hy' := hsub (p ++ [u]) hwpu hwipu
  have hYp := hY Hp (wf_embed H ℓ hH hℓ p hwp) (width_embed (w + 1) w H ℓ hH hWH hℓ hk p hwip)
  have hYq := hY Hq (wf_embed H ℓ hH hℓ _ hwpu) (width_embed (w + 1) w H ℓ hH hWH hℓ hk _ hwipu)
  have hsp : ∑ a ∈ S, Y Hp (ℓ ++ a) = tau (restr Y H ℓ) p := by
    unfold tau
    exact sum_subset_support (layer p) S _ Finset.subset_union_left (fun v hv => hy.2.1 v hv)
  have hsq : ∑ a ∈ S, Y Hq (ℓ ++ a) = tau (restr Y H ℓ) (p ++ [u]) := by
    unfold tau
    exact sum_subset_support (layer (p ++ [u])) S _ Finset.subset_union_right
      (fun v hv => hy'.2.1 v hv)
  rw [hsp, hsq] at hdec
  unfold scost
  rw [hHq, hunion]
  have htr : transport S (restr Y H ℓ p) (restr Y H ℓ (p ++ [u])) =
      transport S (fun a => Y Hp (ℓ ++ a)) (fun a => Y Hq (ℓ ++ a)) := rfl
  rw [show layer p ∪ layer (p ++ [u]) = S from rfl, htr]
  set d := tau (restr Y H ℓ) (p ++ [u]) - tau (restr Y H ℓ) p
  have hτ : |d| * Pin ≤ |d| * ((ℓ.length - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hPin (abs_nonneg _)
  have hOsum : ∑ x ∈ O, β x * Y Hp x - ∑ x ∈ O, β x * Y Hq x ≤
      ∑ x ∈ O, (x.length : ℝ) * |Y Hp x - Y Hq x| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hb0, hb1⟩ := hβ x hx
    have h1 : β x * Y Hp x - β x * Y Hq x = β x * (Y Hp x - Y Hq x) := by ring
    rw [h1]
    calc β x * (Y Hp x - Y Hq x) ≤ β x * |Y Hp x - Y Hq x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hb0
      _ ≤ (x.length : ℝ) * |Y Hp x - Y Hq x| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
  have hAt : A * tau Y Hp - A * tau Y Hq ≤ Pout * |tau Y Hq - tau Y Hp| := by
    have : A * tau Y Hp - A * tau Y Hq = A * (-(tau Y Hq - tau Y Hp)) := by ring
    rw [this]
    calc A * (-(tau Y Hq - tau Y Hp)) ≤ A * |tau Y Hq - tau Y Hp| :=
          mul_le_mul_of_nonneg_left (by rw [← abs_neg]; exact le_abs_self _) hA
      _ ≤ Pout * |tau Y Hq - tau Y Hp| := mul_le_mul_of_nonneg_right hAP (abs_nonneg _)
  have hd' : |tau (restr Y H ℓ) p - tau (restr Y H ℓ) (p ++ [u])| = |d| := by
    rw [abs_sub_comm]
  rw [hd'] at hdec
  nlinarith [hτ, hOsum, hAt, hdec]
end CollectiveTreeExploration.Async.LB.BCR
namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem pathsum_snoc' (c : List Update → Update → ℝ) (H us : List Update) (u : Update) :
    pathsum c H (us ++ [u]) = pathsum c H us + c (H ++ us) u := by
  rw [pathsum_append]; simp [pathsum]
theorem window_value (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (σ : ℕ) (hσ : 1 ≤ σ) (Y : FracAlg) (hY : SubFeas (w + 1) Y)
    (H : List Update) (hH : WellFormed H) (hWH : HasWidth (w + 1) H)
    (ℓ : List ℕ) (O : Finset (List ℕ)) (hlay : layer H = insert ℓ O) (hℓO : ℓ ∉ O)
    (hOc : O.card ≤ 1)
    (hOℓ : ∀ x ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → ¬ u <+: ℓ)
    (hOO : ∀ x ∈ O, ∀ x' ∈ O, ∀ u : List ℕ, u ≠ [] → u <+: x → u <+: x' → x = x')
    (Pout A : ℝ) (β : List ℕ → ℝ)
    (hPin : C * ((σ * D : ℕ) : ℝ) ≤ ((ℓ.length - 1 : ℕ) : ℝ)) (hA : 0 ≤ A) (hAP : A ≤ Pout)
    (hβ : ∀ x ∈ O, 0 ≤ β x ∧ β x ≤ x.length)
    (V : List ℕ → List Update → ℝ)
    (hV : ∀ vs t, Adv.Path (G σ) vs t →
      A * tau Y (H ++ vs.map (Adv.embedU ℓ)) + ∑ x ∈ O, β x * Y (H ++ vs.map (Adv.embedU ℓ)) x ≤
        V (ℓ ++ t) (H ++ vs.map (Adv.embedU ℓ))) :
    C * ((σ * D : ℕ) : ℝ) * Y H ℓ + (A * tau Y H + ∑ x ∈ O, β x * Y H x) ≤
      Adv.E (scost Pout Y) V (Adv.embed ℓ (G σ)) H := by
  obtain ⟨hsub, hstep⟩ := window_core w Y hY H hH hWH ℓ O hlay hℓO hOc hOℓ hOO
  obtain ⟨hgood, hlow⟩ := hG σ hσ
  have hl := hlow (restr Y H ℓ) hsub
  have ht0 : tau (restr Y H ℓ) [] = Y H ℓ := by
    simp [tau, layer_nil, restr]
  rw [ht0] at hl
  have hE := Adv.E_embed (scost Pout Y) V ℓ H (G σ) []
  simp only [List.map_nil, List.append_nil] at hE
  rw [hE]
  set Φ : List Update → ℝ := fun p =>
    A * tau Y (H ++ p.map (Adv.embedU ℓ)) + ∑ x ∈ O, β x * Y (H ++ p.map (Adv.embedU ℓ)) x
  have hΦ0 : Φ [] = A * tau Y H + ∑ x ∈ O, β x * Y H x := by simp [Φ]
  have key := Adv.E_le_of_path_aux (scost (C * ((σ * D : ℕ) : ℝ)) (restr Y H ℓ))
    (fun h u => scost Pout Y (H ++ h.map (Adv.embedU ℓ)) (Adv.embedU ℓ u))
    (fun _ _ => (0 : ℝ)) (fun t h => V (ℓ ++ t) (H ++ h.map (Adv.embedU ℓ))) (G σ) []
    (Φ []) 0 (by
      intro vs t hp
      obtain ⟨hwv, hwiv, -⟩ := hgood vs t hp
      have pre : ∀ p, p <+: vs →
          Φ [] + pathsum (scost (C * ((σ * D : ℕ) : ℝ)) (restr Y H ℓ)) [] p ≤
            pathsum (fun h u => scost Pout Y (H ++ h.map (Adv.embedU ℓ)) (Adv.embedU ℓ u)) [] p +
              Φ p := by
        intro p
        induction p using List.reverseRecOn with
        | nil => simp [pathsum]
        | append_singleton p u ih =>
          intro hp'
          have hpp : p <+: vs := (List.prefix_append _ _).trans hp'
          have h1 := ih hpp
          have h2 := hstep (C * ((σ * D : ℕ) : ℝ)) Pout A β hPin hA hAP hβ p u
            (wf_of_prefix hwv hp') (width_of_prefix hwiv hp')
          rw [pathsum_snoc', pathsum_snoc']
          simp only [List.nil_append]
          simp only [Φ] at h1 ⊢
          linarith
      have := pre vs (List.prefix_refl _)
      have hv := hV vs t hp
      simp only [List.nil_append, Φ] at this hv ⊢
      linarith)
  rw [hΦ0] at key
  simp only [zero_add] at key
  linarith
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem head_of_prefix {u x : List ℕ} (h : u <+: x) (hu : u ≠ []) : x.head? = u.head? := by
  obtain ⟨t, rfl⟩ := h
  cases u with
  | nil => exact absurd rfl hu
  | cons c u => simp
theorem not_prefix_of_heads {a b : List ℕ} (hab : a.head? ≠ b.head?) :
    ∀ u : List ℕ, u ≠ [] → u <+: b → ¬ u <+: a := by
  intro u hu hb ha
  exact hab ((head_of_prefix ha hu).trans (head_of_prefix hb hu).symm)
theorem head_append {a t : List ℕ} (ha : a ≠ []) : (a ++ t).head? = a.head? := by
  cases a with
  | nil => exact absurd rfl ha
  | cons c a => simp
theorem window_inv (w : ℕ) (H : List Update) (hH : WellFormed H) (hWH : HasWidth (w + 1) H)
    (ℓ : List ℕ) (O : Finset (List ℕ)) (hlay : layer H = insert ℓ O) (hℓO : ℓ ∉ O)
    (hOc : O.card ≤ 1) (σD : ℕ) (vs : List Update) (t : List ℕ)
    (hvs : WellFormed vs ∧ HasWidth w vs ∧ layer vs = {t} ∧ t.length = σD) :
    WellFormed (H ++ vs.map (Adv.embedU ℓ)) ∧ HasWidth (w + 1) (H ++ vs.map (Adv.embedU ℓ)) ∧
      layer (H ++ vs.map (Adv.embedU ℓ)) = insert (ℓ ++ t) O ∧ (ℓ ++ t).length = ℓ.length + σD := by
  obtain ⟨h1, h2, h3, h4⟩ := hvs
  have hℓ : ℓ ∈ layer H := by rw [hlay]; exact Finset.mem_insert_self _ _
  have hk : (layer H).card - 1 + w ≤ w + 1 := by
    rw [hlay, Finset.card_insert_of_notMem hℓO]; omega
  refine ⟨wf_embed H ℓ hH hℓ vs h1, width_embed (w + 1) w H ℓ hH hWH hℓ hk vs h2, ?_, by simp [h4]⟩
  rw [layer_embed_end H ℓ hH hℓ vs t h3, hlay, Finset.erase_insert hℓO]
theorem tau_pair (Y : FracAlg) (H : List Update) (a b : List ℕ) (hab : a ≠ b)
    (hl : layer H = {a, b}) : tau Y H = Y H a + Y H b := by
  unfold tau; rw [hl, Finset.sum_pair hab]
theorem tau_single (Y : FracAlg) (H : List Update) (a : List ℕ) (hl : layer H = {a}) :
    tau Y H = Y H a := by
  unfold tau; rw [hl, Finset.sum_singleton]
theorem tau_nonneg' {w : ℕ} {Y : FracAlg} (hY : SubFeas w Y) {H : List Update} (hH : WellFormed H)
    (hWH : HasWidth w H) : 0 ≤ tau Y H := by
  unfold tau; exact Finset.sum_nonneg (fun v _ => (hY H hH hWH).1 v)
theorem scost_ge_drift (P : ℝ) (Y : FracAlg) (H : List Update) (u : Update) :
    P * |tau Y (H ++ [u]) - tau Y H| ≤ scost P Y H u := by
  unfold scost; linarith [transport_nonneg (layer H ∪ layer (H ++ [u])) (Y H) (Y (H ++ [u]))]
section
variable (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
  (Y : FracAlg) (hY : SubFeas (w + 1) Y) (P : ℝ)
include hG hY in
theorem stage3_value (σ : ℕ) (hσ : 1 ≤ σ) (hC : 0 ≤ C) :
    ∀ k : ℕ, ∀ (H : List Update) (ℓ : List ℕ), WellFormed H → HasWidth (w + 1) H →
      layer H = {ℓ} → C * ((σ * D : ℕ) : ℝ) ≤ ((ℓ.length - 1 : ℕ) : ℝ) →
      (k : ℝ) * (C * ((σ * D : ℕ) : ℝ)) ≤ P →
      (k : ℝ) * (C * ((σ * D : ℕ) : ℝ)) * tau Y H ≤
        Adv.E (scost P Y) (fun _ _ => 0) (stage3 G σ k ℓ) H := by
  intro k
  induction k with
  | zero => intro H ℓ _ _ _ _ _; simp [stage3, Adv.E]
  | succ k ih =>
    intro H ℓ hH hWH hl hlen hP
    simp only [stage3]
    rw [Adv.E_bind]
    set d := C * ((σ * D : ℕ) : ℝ)
    have hd : 0 ≤ d := by positivity
    have hA : (k : ℝ) * d ≤ P := by
      have : (k : ℝ) * d ≤ ((k + 1 : ℕ) : ℝ) * d := by
        apply mul_le_mul_of_nonneg_right _ hd; push_cast; linarith
      linarith
    have hgood := (hG σ hσ).1
    have := window_value w C D G hG σ hσ Y hY H hH hWH ℓ ∅ (by rw [hl]; rfl) (by simp)
      (by simp) (by simp) (by simp) P ((k : ℝ) * d) (fun _ => 0) hlen (by positivity) hA
      (by simp) (fun ℓ' H' => Adv.E (scost P Y) (fun _ _ => 0) (stage3 G σ k ℓ') H')
      (by
        intro vs t hp
        obtain ⟨g1, g2, g3, g4, -⟩ := hgood vs t hp
        obtain ⟨i1, i2, i3, i4⟩ := window_inv w H hH hWH ℓ ∅ (by rw [hl]; rfl) (by simp)
          (by simp) (σ * D) vs t ⟨g1, g2, g3, g4⟩
        simp only [Finset.sum_empty, add_zero]
        refine ih _ _ i1 i2 (by rw [i3]; rfl) ?_ hA
        refine le_trans hlen ?_
        exact_mod_cast (by omega : ℓ.length - 1 ≤ (ℓ ++ t).length - 1))
    simp only [Finset.sum_empty, add_zero] at this
    rw [tau_single Y H ℓ hl] at this ⊢
    push_cast
    linarith
theorem Gf_bounds (m : ℕ) : ∀ r nL nR : ℕ, nL + nR + r ≤ 2 * m →
    0 ≤ Gf m r nL nR ∧ Gf m r nL nR ≤ 2 * (m : ℝ) + r := by
  intro r
  induction r with
  | zero =>
    intro nL nR h
    simp only [Gf]
    have : ((min nL nR : ℕ) : ℝ) ≤ 2 * m := by
      have : min nL nR ≤ 2 * m := le_trans (min_le_left _ _) (by omega)
      exact_mod_cast this
    constructor
    · linarith
    · simp
  | succ r ih =>
    intro nL nR h
    simp only [Gf]
    obtain ⟨a1, a2⟩ := ih (nL + 1) nR (by omega)
    obtain ⟨b1, b2⟩ := ih nL (nR + 1) (by omega)
    push_cast
    constructor <;> linarith
include hG hY in
theorem stage2_value (σ : ℕ) (hσ : 1 ≤ σ) (hC : 0 ≤ C) (m : ℕ)
    (hP : 3 * (m : ℝ) * (C * ((σ * D : ℕ) : ℝ)) ≤ P) :
    ∀ r nL nR : ℕ, nL + nR + r = m → ∀ (H : List Update) (a b : List ℕ),
      WellFormed H → HasWidth (w + 1) H → layer H = {a, b} →
      a.head? = some 0 → b.head? = some 1 →
      C * ((σ * D : ℕ) : ℝ) ≤ ((a.length - 1 : ℕ) : ℝ) →
      C * ((σ * D : ℕ) : ℝ) ≤ ((b.length - 1 : ℕ) : ℝ) →
      C * ((σ * D : ℕ) : ℝ) * Gf m r nL nR * tau Y H ≤
        Adv.E (scost P Y) (fun _ _ => 0) (stage2 G σ m r a b nL nR) H := by
  set d := C * ((σ * D : ℕ) : ℝ) with hd_def
  have hd : 0 ≤ d := by positivity
  intro r
  induction r with
  | zero =>
    intro nL nR hm H a b hH hWH hl ha hb hla hlb
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have hτ0 := tau_nonneg' hY hH hWH
    have kill : ∀ (x y : List ℕ) (k : ℕ), layer H = {x, y} → x ≠ y →
        C * ((σ * D : ℕ) : ℝ) ≤ ((y.length - 1 : ℕ) : ℝ) → k ≤ 2 * m →
        (k : ℝ) * d * tau Y H ≤
          Adv.E (scost P Y) (fun _ _ => 0) (Adv.emit (x, 0) (stage3 G σ k y)) H := by
      intro x y k hlxy hxy hly hk
      simp only [Adv.E]
      have hl' : layer (H ++ [(x, 0)]) = {y} := by
        rw [layer_snoc, hlxy]
        ext v; simp [applyUpdate]
        rintro rfl; exact fun h => hxy h.symm
      have hw' : WellFormed (H ++ [(x, 0)]) := by
        rw [wf_snoc]; refine ⟨hH, by rw [hlxy]; simp, by rw [hl']; simp⟩
      have hwi' : HasWidth (w + 1) (H ++ [(x, 0)]) := by
        rw [width_snoc]; refine ⟨hWH, by rw [hl']; simp⟩
      have hkP : (k : ℝ) * d ≤ P := by
        have : (k : ℝ) ≤ 3 * m := by
          have : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        nlinarith
      have h3 := stage3_value w C D G hG Y hY P σ hσ hC k (H ++ [(x, 0)]) y hw' hwi' hl' hly hkP
      have h4 := scost_ge_drift P Y H (x, 0)
      have hkd : 0 ≤ (k : ℝ) * d := by positivity
      have habs := neg_abs_le (tau Y (H ++ [(x, 0)]) - tau Y H)
      nlinarith [mul_le_mul_of_nonneg_right hkP (abs_nonneg (tau Y (H ++ [(x, 0)]) - tau Y H))]
    simp only [stage2]
    split_ifs with hn
    · have := kill a b (2 * m - nR) hl hab hlb (by omega)
      simp only [Gf]
      rw [min_eq_right hn]
      have e : ((2 * m - nR : ℕ) : ℝ) = 2 * (m : ℝ) - (nR : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at this; linarith
    · have hl2 : layer H = {b, a} := by rw [hl, Finset.pair_comm]
      have := kill b a (2 * m - nL) hl2 hab.symm hla (by omega)
      simp only [Gf]
      rw [min_eq_left (by omega)]
      have e : ((2 * m - nL : ℕ) : ℝ) = 2 * (m : ℝ) - (nL : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at this; linarith
  | succ r ih =>
    intro nL nR hm H a b hH hWH hl ha hb hla hlb
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have ha0 : a ≠ [] := by intro e; rw [e] at ha; simp at ha
    have hb0 : b ≠ [] := by intro e; rw [e] at hb; simp at hb
    have hhd : a.head? ≠ b.head? := by rw [ha, hb]; simp
    simp only [stage2, Adv.E]
    rw [Fin.sum_univ_two]
    simp only [show ((0 : Fin 2) = 0) = True from eq_true rfl, ite_true,
      show ((1 : Fin 2) = 0) = False from eq_false (by decide), ite_false]
    rw [Adv.E_bind, Adv.E_bind]
    have hgood := (hG σ hσ).1
    obtain ⟨gA0, gA1⟩ := Gf_bounds m r (nL + 1) nR (by omega)
    obtain ⟨gB0, gB1⟩ := Gf_bounds m r nL (nR + 1) (by omega)
    have hAP : d * Gf m r (nL + 1) nR ≤ P := by
      have : Gf m r (nL + 1) nR ≤ 3 * m := by
        have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
        linarith
      nlinarith
    have hBP : d * Gf m r nL (nR + 1) ≤ P := by
      have : Gf m r nL (nR + 1) ≤ 3 * m := by
        have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
        linarith
      nlinarith
    have hL := window_value w C D G hG σ hσ Y hY H hH hWH a {b} (by rw [hl])
      (by simp [hab]) (by simp) (fun x hx => by
        rw [Finset.mem_singleton] at hx; subst hx; exact not_prefix_of_heads hhd)
      (fun x hx x' hx' _ _ _ _ => by rw [Finset.mem_singleton] at hx hx'; rw [hx, hx'])
      P (d * Gf m r (nL + 1) nR) (fun _ => 0) hla (by positivity) hAP (by simp)
      (fun a' H' => Adv.E (scost P Y) (fun _ _ => 0) (stage2 G σ m r a' b (nL + 1) nR) H')
      (by
        intro vs t hp
        obtain ⟨g1, g2, g3, g4, -⟩ := hgood vs t hp
        obtain ⟨i1, i2, i3, i4⟩ := window_inv w H hH hWH a {b} (by rw [hl])
          (by simp [hab]) (by simp) (σ * D) vs t ⟨g1, g2, g3, g4⟩
        simp only [Finset.sum_singleton, zero_mul, add_zero]
        refine ih (nL + 1) nR (by omega) _ _ _ i1 i2 (by rw [i3])
          (by rw [head_append ha0, ha]) hb ?_ hlb
        refine le_trans hla ?_
        exact_mod_cast (by omega : a.length - 1 ≤ (a ++ t).length - 1))
    have hR := window_value w C D G hG σ hσ Y hY H hH hWH b {a}
      (by rw [hl, Finset.pair_comm])
      (by simp [hab.symm]) (by simp) (fun x hx => by
        rw [Finset.mem_singleton] at hx; subst hx; exact not_prefix_of_heads hhd.symm)
      (fun x hx x' hx' _ _ _ _ => by rw [Finset.mem_singleton] at hx hx'; rw [hx, hx'])
      P (d * Gf m r nL (nR + 1)) (fun _ => 0) hlb (by positivity) hBP (by simp)
      (fun b' H' => Adv.E (scost P Y) (fun _ _ => 0) (stage2 G σ m r a b' nL (nR + 1)) H')
      (by
        intro vs t hp
        obtain ⟨g1, g2, g3, g4, -⟩ := hgood vs t hp
        obtain ⟨i1, i2, i3, i4⟩ := window_inv w H hH hWH b {a}
          (by rw [hl, Finset.pair_comm])
          (by simp [hab.symm]) (by simp) (σ * D) vs t ⟨g1, g2, g3, g4⟩
        simp only [Finset.sum_singleton, zero_mul, add_zero]
        refine ih nL (nR + 1) (by omega) _ _ _ i1 i2 (by rw [i3, Finset.pair_comm])
          ha (by rw [head_append hb0, hb]) hla ?_
        refine le_trans hlb ?_
        exact_mod_cast (by omega : b.length - 1 ≤ (b ++ t).length - 1))
    simp only [Finset.sum_singleton, zero_mul, add_zero] at hL hR
    have hτ := tau_pair Y H a b hab hl
    simp only [Gf]
    rw [hτ] at hL hR ⊢
    push_cast
    nlinarith [hL, hR]
include hG hY in
theorem stage1_value (σ : ℕ) (hσ : 1 ≤ σ) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∀ (H : List Update) (a b : List ℕ) (g : List ℕ × List ℕ → List Update → ℝ) (K : ℝ),
      WellFormed H → HasWidth (w + 1) H → layer H = {a, b} →
      a.head? = some 0 → b.head? = some 1 → a.length = b.length →
      C * ((σ * D : ℕ) : ℝ) ≤ ((a.length - 1 : ℕ) : ℝ) →
      0 ≤ K → (n : ℝ) * (C * ((σ * D : ℕ) : ℝ)) + K ≤ P →
      (∀ (H' : List Update) (a' b' : List ℕ), WellFormed H' → HasWidth (w + 1) H' →
        layer H' = {a', b'} → a'.head? = some 0 → b'.head? = some 1 →
        a'.length = a.length + n * (σ * D) → b'.length = b.length + n * (σ * D) →
        K * tau Y H' ≤ g (a', b') H') →
      ((n : ℝ) * (C * ((σ * D : ℕ) : ℝ)) + K) * tau Y H ≤
        Adv.E (scost P Y) g (stage1 G σ n a b) H := by
  set d := C * ((σ * D : ℕ) : ℝ) with hd_def
  have hd : 0 ≤ d := by positivity
  intro n
  induction n with
  | zero =>
    intro H a b g K hH hWH hl ha hb hab_len hla hK hP hg
    simp only [stage1, Adv.E]
    have := hg H a b hH hWH hl ha hb (by simp) (by simp)
    simpa using this
  | succ n ih =>
    intro H a b g K hH hWH hl ha hb hab_len hla hK hP hg
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have ha0 : a ≠ [] := by intro e; rw [e] at ha; simp at ha
    have hb0 : b ≠ [] := by intro e; rw [e] at hb; simp at hb
    have hhd : a.head? ≠ b.head? := by rw [ha, hb]; simp
    have hgood := (hG σ hσ).1
    simp only [stage1]
    rw [Adv.E_bind]
    have hmidP : (n : ℝ) * d + K ≤ P := by push_cast at hP; linarith
    have hmid0 : 0 ≤ (n : ℝ) * d + K := by positivity
    have hlb : d ≤ ((b.length - 1 : ℕ) : ℝ) := by rw [← hab_len]; exact hla
    have hdb : d ≤ (b.length : ℝ) := by
      refine le_trans hlb ?_; exact_mod_cast (by omega : b.length - 1 ≤ b.length)
    have hL := window_value w C D G hG σ hσ Y hY H hH hWH a {b} (by rw [hl])
      (by simp [hab]) (by simp) (fun x hx => by
        rw [Finset.mem_singleton] at hx; subst hx; exact not_prefix_of_heads hhd)
      (fun x hx x' hx' _ _ _ _ => by rw [Finset.mem_singleton] at hx hx'; rw [hx, hx'])
      P ((n : ℝ) * d + K) (fun _ => d) hla hmid0 hmidP
      (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hd, hdb⟩)
      (fun a' H' => Adv.E (scost P Y) g ((Adv.embed b (G σ)).bind fun b' => stage1 G σ n a' b') H')
      (by
        intro vs t hp
        obtain ⟨g1, g2, g3, g4, -⟩ := hgood vs t hp
        obtain ⟨i1, i2, i3, i4⟩ := window_inv w H hH hWH a {b} (by rw [hl])
          (by simp [hab]) (by simp) (σ * D) vs t ⟨g1, g2, g3, g4⟩
        set H' := H ++ vs.map (Adv.embedU a)
        simp only [Finset.sum_singleton]
        rw [Adv.E_bind]
        have hab' : a ++ t ≠ b := by
          intro e; have := congrArg List.head? e; rw [head_append ha0, ha, hb] at this; simp at this
        have hhd' : (a ++ t).head? ≠ b.head? := by rw [head_append ha0, ha, hb]; simp
        have hR := window_value w C D G hG σ hσ Y hY H' i1 i2 b {a ++ t}
          (by rw [i3, Finset.pair_comm]) (by simp [hab'.symm]) (by simp)
          (fun x hx => by
            rw [Finset.mem_singleton] at hx; subst hx; exact not_prefix_of_heads hhd'.symm)
          (fun x hx x' hx' _ _ _ _ => by rw [Finset.mem_singleton] at hx hx'; rw [hx, hx'])
          P ((n : ℝ) * d + K) (fun _ => 0) hlb hmid0 hmidP (by simp)
          (fun b' H'' => Adv.E (scost P Y) g (stage1 G σ n (a ++ t) b') H'')
          (by
            intro vs' t' hp'
            obtain ⟨g1', g2', g3', g4', -⟩ := hgood vs' t' hp'
            obtain ⟨j1, j2, j3, j4⟩ := window_inv w H' i1 i2 b {a ++ t}
              (by rw [i3, Finset.pair_comm]) (by simp [hab'.symm]) (by simp) (σ * D) vs' t'
              ⟨g1', g2', g3', g4'⟩
            simp only [Finset.sum_singleton, zero_mul, add_zero]
            refine ih _ (a ++ t) (b ++ t') g K j1 j2 (by rw [j3, Finset.pair_comm])
              (by rw [head_append ha0, ha]) (by rw [head_append hb0, hb])
              (by rw [i4, j4, hab_len]) ?_ hK hmidP ?_
            · refine le_trans hla ?_
              exact_mod_cast (by omega : a.length - 1 ≤ (a ++ t).length - 1)
            · intro H3 a3 b3 k1 k2 k3 k4 k5 k6 k7
              refine hg H3 a3 b3 k1 k2 k3 k4 k5 ?_ ?_
              · rw [k6, i4]; ring
              · rw [k7, j4]; ring)
        simp only [Finset.sum_singleton, zero_mul, add_zero] at hR
        linarith)
    simp only [Finset.sum_singleton] at hL
    have hτ := tau_pair Y H a b hab hl
    rw [hτ] at hL ⊢
    push_cast
    nlinarith [hL]
end
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
noncomputable section
def rad : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => rad n (fun x => (f (x + 1) + f (x - 1)) / 2)
theorem rad_add (n : ℕ) : ∀ f g : ℤ → ℝ, rad n (fun x => f x + g x) = rad n f + rad n g := by
  induction n with
  | zero => intro f g; simp [rad]
  | succ n ih =>
    intro f g
    simp only [rad]
    rw [← ih]
    congr 1; funext x; ring
theorem rad_smul (n : ℕ) : ∀ (c : ℝ) (f : ℤ → ℝ), rad n (fun x => c * f x) = c * rad n f := by
  induction n with
  | zero => intro c f; simp [rad]
  | succ n ih =>
    intro c f
    simp only [rad]
    rw [← ih]
    congr 1; funext x; ring
theorem rad_const (n : ℕ) : ∀ c : ℝ, rad n (fun _ => c) = c := by
  induction n with
  | zero => intro c; simp [rad]
  | succ n ih =>
    intro c
    simp only [rad]
    rw [show (fun _ : ℤ => (c + c) / 2) = fun _ => c by funext; ring]
    exact ih c
theorem rad_mono (n : ℕ) : ∀ f g : ℤ → ℝ, (∀ x, f x ≤ g x) → rad n f ≤ rad n g := by
  induction n with
  | zero => intro f g h; simp [rad, h]
  | succ n ih =>
    intro f g h
    simp only [rad]
    apply ih
    intro x
    have := h (x + 1); have := h (x - 1); linarith
theorem rad_congr (n : ℕ) (f g : ℤ → ℝ) (h : ∀ x, f x = g x) : rad n f = rad n g := by
  rw [show f = g from funext h]
theorem rad_sq (n : ℕ) : rad n (fun x => ((x : ℝ)) ^ 2) = n := by
  induction n with
  | zero => simp [rad]
  | succ n ih =>
    simp only [rad]
    rw [rad_congr n _ (fun x => ((x : ℝ)) ^ 2 + 1) (by intro x; push_cast; ring), rad_add, ih,
      rad_const]
    push_cast; ring
theorem rad_four (n : ℕ) : rad n (fun x => ((x : ℝ)) ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  induction n with
  | zero => simp [rad]
  | succ n ih =>
    simp only [rad]
    rw [rad_congr n _ (fun x => ((x : ℝ)) ^ 4 + (6 * ((x : ℝ)) ^ 2 + 1))
      (by intro x; push_cast; ring), rad_add, ih, rad_add, rad_smul, rad_sq, rad_const]
    push_cast; ring
theorem abs_ge_poly (x t : ℝ) (ht : 0 < t) : x ^ 2 / t - x ^ 4 / (4 * t ^ 3) ≤ |x| := by
  set u := |x| / t with hu
  have hu0 : 0 ≤ u := by positivity
  have hx : |x| = u * t := by rw [hu]; field_simp
  have h2 : x ^ 2 = (u * t) ^ 2 := by rw [← hx, sq_abs]
  have h4 : x ^ 4 = (u * t) ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4, hx]
  have key : u ^ 2 - u ^ 4 / 4 ≤ u := by
    nlinarith [mul_nonneg (sq_nonneg (u - 6 / 5)) (by linarith : (0 : ℝ) ≤ u + 12 / 5),
      mul_nonneg hu0 (mul_nonneg (sq_nonneg (u - 6 / 5)) (by linarith : (0 : ℝ) ≤ u + 12 / 5))]
  have : (u * t) ^ 2 / t - (u * t) ^ 4 / (4 * t ^ 3) = (u ^ 2 - u ^ 4 / 4) * t := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right key ht.le
theorem rad_abs_ge (n : ℕ) (hn : 1 ≤ n) : Real.sqrt n / 4 ≤ rad n (fun x => |((x : ℝ))|) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := Real.sqrt n with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = n := Real.sq_sqrt (by linarith)
  have hle : rad n (fun x => ((x : ℝ)) ^ 2 * (1 / t) + ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3)))) ≤
      rad n (fun x => |((x : ℝ))|) := by
    apply rad_mono
    intro x
    have := abs_ge_poly (x : ℝ) t htpos
    have e : ((x : ℝ)) ^ 2 * (1 / t) + ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3))) =
        (x : ℝ) ^ 2 / t - (x : ℝ) ^ 4 / (4 * t ^ 3) := by ring
    rw [e]; exact this
  rw [rad_add] at hle
  rw [rad_congr n (fun x => ((x : ℝ)) ^ 2 * (1 / t)) (fun x => (1 / t) * ((x : ℝ)) ^ 2)
    (by intro; ring), rad_smul, rad_sq,
    rad_congr n (fun x => ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3))))
      (fun x => (-(1 / (4 * t ^ 3))) * ((x : ℝ)) ^ 4) (by intro; ring), rad_smul, rad_four] at hle
  refine le_trans ?_ hle
  rw [← ht2]
  have h3 : t ^ 3 = t * t ^ 2 := by ring
  field_simp
  nlinarith [htpos, sq_nonneg t, pow_pos htpos 3, pow_pos htpos 4]
theorem Gf_eq (m : ℕ) (r : ℕ) : ∀ nL nR : ℕ, nL + nR + r = m →
    Gf m r nL nR = r / 2 + 3 * (m : ℝ) / 2 +
      rad r (fun x => |((nL : ℝ)) - nR + x|) / 2 := by
  induction r with
  | zero =>
    intro nL nR h
    simp only [Gf, rad]
    have hm : (m : ℝ) = nL + nR := by exact_mod_cast (by omega : m = nL + nR)
    rcases le_total nL nR with hl | hl
    · rw [min_eq_left hl]
      have : (nL : ℝ) ≤ nR := by exact_mod_cast hl
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; rw [hm]; ring
    · rw [min_eq_right hl]
      have : (nR : ℝ) ≤ nL := by exact_mod_cast hl
      rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; rw [hm]; ring
  | succ r ih =>
    intro nL nR h
    simp only [Gf]
    rw [ih (nL + 1) nR (by omega), ih nL (nR + 1) (by omega)]
    simp only [rad]
    rw [rad_congr r (fun x => (|((nL : ℝ)) - nR + ((x + 1 : ℤ) : ℝ)| +
        |((nL : ℝ)) - nR + ((x - 1 : ℤ) : ℝ)|) / 2)
      (fun x => (1 / 2) * |(((nL + 1 : ℕ)) : ℝ) - nR + x| + (1 / 2) * |((nL : ℝ)) -
        ((nR + 1 : ℕ) : ℝ) + x|) (by intro x; push_cast; ring_nf), rad_add, rad_smul, rad_smul]
    push_cast; ring
theorem Gf_ge' (m : ℕ) (hm : 1 ≤ m) : 2 * (m : ℝ) + Real.sqrt m / 8 ≤ Gf m m 0 0 := by
  rw [Gf_eq m m 0 0 (by omega)]
  have := rad_abs_ge m hm
  have e : rad m (fun x => |((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + x|) = rad m (fun x => |((x : ℝ))|) :=
    rad_congr m _ _ (by intro x; simp)
  rw [e]
  linarith
end
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem E_chain (c : List Update → Update → ℝ) (g : List ℕ → List Update → ℝ) :
    ∀ (n : ℕ) (ℓ : List ℕ) (H : List Update),
      Adv.E c g (chain ℓ n) H = pathsum c H (chainList ℓ n) + g (ℓ ++ List.replicate n 0)
        (H ++ chainList ℓ n) := by
  intro n
  induction n with
  | zero => intro ℓ H; simp [chain, chainList, Adv.E, pathsum]
  | succ n ih =>
    intro ℓ H
    simp only [chain, Adv.E]
    rw [ih, chainList_succ', pathsum]
    simp [List.replicate_succ]
    ring
theorem drift (P : ℝ) (hP : 0 ≤ P) (Y : FracAlg) :
    ∀ (us H : List Update), P * |tau Y (H ++ us) - tau Y H| ≤ pathsum (scost P Y) H us := by
  intro us
  induction us with
  | nil => intro H; simp [pathsum]
  | cons u us ih =>
    intro H
    simp only [pathsum]
    have h1 := scost_ge_drift P Y H u
    have h2 := ih (H ++ [u])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    have tri : |tau Y (H ++ u :: us) - tau Y H| ≤
        |tau Y (H ++ [u]) - tau Y H| + |tau Y (H ++ u :: us) - tau Y (H ++ [u])| := by
      have := abs_add_le (tau Y (H ++ [u]) - tau Y H) (tau Y (H ++ u :: us) - tau Y (H ++ [u]))
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_left tri hP]
theorem wf_chain (H : List Update) (ℓ : List ℕ) (hH : WellFormed H) (hℓ : ℓ ∈ layer H) :
    ∀ n, WellFormed (H ++ chainList ℓ n) := by
  intro n
  induction n with
  | zero => simpa [chainList] using hH
  | succ n ih =>
    rw [chainList_succ, ← List.append_assoc, wf_snoc]
    refine ⟨ih, ?_, ?_⟩
    · rw [layer_chain H ℓ (AC_layer H hH) hℓ]; exact Finset.mem_insert_self _ _
    · rw [List.append_assoc, ← chainList_succ, layer_chain H ℓ (AC_layer H hH) hℓ]
      exact ⟨_, Finset.mem_insert_self _ _⟩
theorem width_chain (W : ℕ) (H : List Update) (ℓ : List ℕ) (hH : WellFormed H)
    (hW : HasWidth W H) (hℓ : ℓ ∈ layer H) : ∀ n, HasWidth W (H ++ chainList ℓ n) := by
  intro n
  induction n with
  | zero => simpa [chainList] using hW
  | succ n ih =>
    rw [chainList_succ, ← List.append_assoc, width_snoc]
    refine ⟨ih, ?_⟩
    rw [List.append_assoc, ← chainList_succ, layer_chain H ℓ (AC_layer H hH) hℓ]
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_erase_of_mem hℓ]
    have := hW H (List.prefix_refl _)
    have : 1 ≤ (layer H).card := Finset.card_pos.mpr ⟨ℓ, hℓ⟩
    omega
def H0 (n0 : ℕ) : List Update := [([], 2)] ++ chainList [0] n0 ++ chainList [1] n0
theorem layer_fork : layer [([], 2)] = {[0], [1]} := by
  rw [show [([], 2)] = ([] : List Update) ++ [([], 2)] from rfl, layer_snoc, layer_nil]
  ext v; simp [applyUpdate]
  constructor
  · rintro ⟨a, ha, rfl⟩
    interval_cases a <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩
theorem H0_props (w : ℕ) (hw : 1 ≤ w) (n0 : ℕ) :
    WellFormed (H0 n0) ∧ HasWidth (w + 1) (H0 n0) ∧
      layer (H0 n0) = {[0] ++ List.replicate n0 0, [1] ++ List.replicate n0 0} := by
  have hf : WellFormed [([], 2)] := by
    rw [show [([], 2)] = ([] : List Update) ++ [([], 2)] from rfl, wf_snoc]
    refine ⟨wf_nil, by simp [layer_nil], ?_⟩
    simp only [List.nil_append]; rw [layer_fork]; simp
  have hfw : HasWidth (w + 1) [([], 2)] := by
    rw [show [([], 2)] = ([] : List Update) ++ [([], 2)] from rfl, width_snoc]
    refine ⟨width_nil _ (by omega), ?_⟩
    simp only [List.nil_append]; rw [layer_fork]
    rw [Finset.card_pair (by simp)]; omega
  have h0 : [0] ∈ layer [([], 2)] := by rw [layer_fork]; simp
  have l1 := layer_chain [([], 2)] [0] (AC_layer _ hf) h0 n0
  rw [layer_fork] at l1
  have l1' : layer ([([], 2)] ++ chainList [0] n0) = {[0] ++ List.replicate n0 0, [1]} := by
    rw [l1]; congr 1
  have w1 := wf_chain _ _ hf h0 n0
  have ww1 := width_chain (w + 1) _ _ hf hfw h0 n0
  have h1 : [1] ∈ layer ([([], 2)] ++ chainList [0] n0) := by rw [l1']; simp
  have l2 := layer_chain _ [1] (AC_layer _ w1) h1 n0
  rw [l1'] at l2
  refine ⟨wf_chain _ _ w1 h1 n0, width_chain (w + 1) _ _ w1 ww1 h1 n0, ?_⟩
  unfold H0
  rw [l2]
  ext v; simp
  constructor
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inr h
    · exact Or.inl h2
    · exact absurd h2 h1
  · rintro (h | h)
    · right; refine ⟨?_, Or.inl h⟩
      rintro rfl; simp at h
    · exact Or.inl h
end CollectiveTreeExploration.Async.LB.BCR
namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem E_genSucc (c : List Update → Update → ℝ) (G : ℕ → Adv (List ℕ)) (m e s : ℕ) :
    Adv.E c (fun _ _ => 0) (genSucc G m e s) [] =
      pathsum c [] (H0 (s * (1 + e) - 1)) +
      Adv.E c (fun p H => Adv.E c (fun _ _ => 0) (stage2 G (s * m) m m p.1 p.2 0 0) H)
        (stage1 G s (m * m) ([0] ++ List.replicate (s * (1 + e) - 1) 0)
          ([1] ++ List.replicate (s * (1 + e) - 1) 0)) (H0 (s * (1 + e) - 1)) := by
  unfold genSucc
  simp only [Adv.E]
  rw [Adv.E_bind, E_chain, Adv.E_bind, E_chain, Adv.E_bind]
  unfold H0
  rw [pathsum_append, pathsum_append]
  simp [pathsum]
  ring
theorem succ_lower_gen (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hw : 1 ≤ w) (hC0 : 0 ≤ C) (m e : ℕ) (hm1 : 1 ≤ m) (hmC : C ≤ (m : ℝ))
    (heC : C * D ≤ (e : ℝ)) (s : ℕ) (hs : 1 ≤ s) (Y : FracAlg) (hY : SubFeas (w + 1) Y)
    (P : ℝ) (hPeq : P = ((m * m : ℕ) : ℝ) * (C * ((s * D : ℕ) : ℝ)) +
      C * ((s * m * D : ℕ) : ℝ) * Gf m m 0 0) :
    P * tau Y [] ≤ Adv.E (scost P Y) (fun _ _ => 0) (genSucc G m e s) [] := by
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = s * (1 + e) - 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = C * ((s * D : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : ℝ, Gm = Gf m m 0 0 := ⟨_, rfl⟩
  have hGm2 : 2 * (m : ℝ) ≤ Gm := by
    have := Gf_ge' m hm1; have : 0 ≤ Real.sqrt m / 8 := by positivity
    rw [hGm]; linarith
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hdd' : C * ((s * m * D : ℕ) : ℝ) = m * d := by rw [hd]; push_cast; ring
  rw [hdd', ← hGm, ← hd] at hPeq
  have hmd0 : 0 ≤ (m : ℝ) * d := by positivity
  have hK0 : 0 ≤ (m : ℝ) * d * Gm := mul_nonneg hmd0 (by linarith)
  have hP0 : 0 ≤ P := by rw [hPeq]; positivity
  have h3 : 3 * (m : ℝ) * (C * ((s * m * D : ℕ) : ℝ)) ≤ P := by
    rw [hPeq, hdd']; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hGm2 hmd0]
  obtain ⟨hH0, hWH0, hl0⟩ := H0_props w hw n0
  have hn0d : d ≤ ((([0] ++ List.replicate n0 0).length - 1 : ℕ) : ℝ) := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    have h1 : s * (1 + e) - 1 ≥ s * e := by
      have : s * (1 + e) = s + s * e := by ring
      omega
    have h1' : ((s * e : ℕ) : ℝ) ≤ ((1 + n0 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : s * e ≤ 1 + n0 - 1)
    have h2 : d ≤ ((s * e : ℕ) : ℝ) := by
      rw [hd]; push_cast
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith [mul_le_mul_of_nonneg_left heC hs0]
    linarith
  have hS1 := stage1_value w C D G hG Y hY P s hs hC0 (m * m) (H0 n0)
    ([0] ++ List.replicate n0 0) ([1] ++ List.replicate n0 0)
    (fun p H => Adv.E (scost P Y) (fun _ _ => 0) (stage2 G (s * m) m m p.1 p.2 0 0) H)
    ((m : ℝ) * d * Gm)
    hH0 hWH0 hl0 (by simp) (by simp) (by simp)
    (by rw [← hd]; exact hn0d) hK0 (by rw [hPeq, ← hd])
    (by
      intro H' a' b' k1 k2 k3 k4 k5 k6 k7
      have hlen : ∀ x : List ℕ, x.length = 1 + n0 + m * m * (s * D) →
          C * ((s * m * D : ℕ) : ℝ) ≤ ((x.length - 1 : ℕ) : ℝ) := by
        intro x hx
        rw [hdd', hx]
        have : (m : ℝ) * d ≤ ((m * m * (s * D) : ℕ) : ℝ) := by
          rw [hd]; push_cast
          have : (0 : ℝ) ≤ m * (s * D) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hmC this]
        refine le_trans this ?_
        exact_mod_cast (by omega)
      have := stage2_value w C D G hG Y hY P (s * m) (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))) hC0 m h3 m 0 0 (by simp)
        H' a' b' k1 k2 k3 k4 k5 (hlen a' (by rw [k6]; simp; ring))
        (hlen b' (by rw [k7]; simp; ring))
      rw [hdd', ← hGm] at this
      simpa using this)
  rw [E_genSucc, ← hn0]
  have hdr := drift P hP0 Y (H0 n0) []
  simp only [List.nil_append] at hdr
  rw [← hd] at hS1
  have hcoef : ((m * m : ℕ) : ℝ) * d + (m : ℝ) * d * Gm = P := by rw [hPeq]
  have hτ0 := tau_nonneg' hY wf_nil (width_nil (w + 1) (by omega))
  rw [hcoef] at hS1
  have habs := le_abs_self (tau Y [] - tau Y (H0 n0))
  rw [abs_sub_comm] at habs
  nlinarith [mul_le_mul_of_nonneg_left habs hP0]
theorem Cnext_mul (C : ℝ) (D : ℕ) (s : ℕ) :
    Cnext C D * ((s * Dnext C D : ℕ) : ℝ) =
      ((mOf C * mOf C : ℕ) : ℝ) * (C * ((s * D : ℕ) : ℝ)) +
        C * ((s * mOf C * D : ℕ) : ℝ) * Gf (mOf C) (mOf C) 0 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = mOf C := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = eOf C D := ⟨_, rfl⟩
  have hDn : (Dnext C D : ℝ) = 1 + e + 3 * ((m : ℝ) * m) * D := by
    rw [Dnext, ← hm, ← he]; push_cast; ring
  have hDpos : (0 : ℝ) < Dnext C D := by rw [hDn]; positivity
  unfold Cnext
  rw [← hm]
  push_cast
  field_simp
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
def BRun (W L : ℕ) (H us : List Update) : Prop :=
  WellFormed (H ++ us) ∧ HasWidth W (H ++ us) ∧ ∀ p, p <+: us → ∀ v ∈ layer (H ++ p), v.length ≤ L
theorem prefix_append_cases {α : Type} {p u₁ u₂ : List α} (h : p <+: u₁ ++ u₂) :
    p <+: u₁ ∨ ∃ q, q <+: u₂ ∧ p = u₁ ++ q := by
  rcases le_total p.length u₁.length with hl | hl
  · left
    exact List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl
  · right
    obtain ⟨r, hr⟩ := h
    refine ⟨p.drop u₁.length, ?_, ?_⟩
    · have : p = u₁ ++ p.drop u₁.length := by
        have h1 : p.take u₁.length = u₁ := by
          have := congrArg (List.take u₁.length) hr
          rw [List.take_append_of_le_length hl] at this
          simpa using this
        conv_lhs => rw [← List.take_append_drop u₁.length p, h1]
      rw [this, List.append_assoc] at hr
      exact ⟨r, List.append_cancel_left hr⟩
    · have h1 : p.take u₁.length = u₁ := by
        have := congrArg (List.take u₁.length) hr
        rw [List.take_append_of_le_length hl] at this
        simpa using this
      conv_lhs => rw [← List.take_append_drop u₁.length p, h1]
theorem BRun_append {W L : ℕ} {H u₁ u₂ : List Update} (h1 : BRun W L H u₁)
    (h2 : BRun W L (H ++ u₁) u₂) : BRun W L H (u₁ ++ u₂) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨by simpa using b1, by simpa using b2, ?_⟩
  intro p hp v hv
  rcases prefix_append_cases hp with hp' | ⟨q, hq, rfl⟩
  · exact a3 p hp' v hv
  · exact b3 q hq v (by simpa using hv)
theorem BRun_nil {W L : ℕ} {H : List Update} (hH : WellFormed H) (hW : HasWidth W H)
    (hL : ∀ v ∈ layer H, v.length ≤ L) : BRun W L H [] := by
  refine ⟨by simpa using hH, by simpa using hW, ?_⟩
  intro p hp v hv
  rw [List.prefix_nil.mp hp] at hv
  simp at hv; exact hL v hv
theorem prefix_map_cases {p vs : List Update} {f : Update → Update} (h : p <+: vs.map f) :
    ∃ q, q <+: vs ∧ p = q.map f := by
  refine ⟨vs.take p.length, List.take_prefix _ _, ?_⟩
  rw [List.prefix_iff_eq_take.mp h, List.map_take]
  simp
theorem BRun_window (w W L : ℕ) (H : List Update) (hH : WellFormed H) (hWH : HasWidth W H)
    (ℓ : List ℕ) (O : Finset (List ℕ)) (hlay : layer H = insert ℓ O) (hℓO : ℓ ∉ O)
    (hk : O.card + w ≤ W) (hO : ∀ x ∈ O, x.length ≤ L) (σD : ℕ) (hℓL : ℓ.length + σD ≤ L)
    (vs : List Update) (t : List ℕ)
    (hvs : WellFormed vs ∧ HasWidth w vs ∧ layer vs = {t} ∧ t.length = σD ∧
      ∀ p, p <+: vs → ∀ v ∈ layer p, v.length ≤ σD) :
    BRun W L H (vs.map (Adv.embedU ℓ)) ∧
      layer (H ++ vs.map (Adv.embedU ℓ)) = insert (ℓ ++ t) O ∧ (ℓ ++ t).length = ℓ.length + σD := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hvs
  have hℓ : ℓ ∈ layer H := by rw [hlay]; exact Finset.mem_insert_self _ _
  have hAC := AC_layer H hH
  have herase : (layer H).erase ℓ = O := by rw [hlay, Finset.erase_insert hℓO]
  have hk' : (layer H).card - 1 + w ≤ W := by
    rw [hlay, Finset.card_insert_of_notMem hℓO]; omega
  refine ⟨⟨wf_embed H ℓ hH hℓ vs h1, width_embed W w H ℓ hH hWH hℓ hk' vs h2, ?_⟩, ?_, by simp [h4]⟩
  · intro p hp v hv
    obtain ⟨q, hq, rfl⟩ := prefix_map_cases hp
    rw [layer_embed H ℓ hAC hℓ, herase, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with hv | ⟨b, hb, rfl⟩
    · exact hO v hv
    · have := h5 q hq b hb
      simp; omega
  · rw [layer_embed_end H ℓ hH hℓ vs t h3, herase]
theorem path_stage3 (w : ℕ) (D : ℕ) (G : ℕ → Adv (List ℕ))
    (hGood : ∀ σ : ℕ, 1 ≤ σ → Good w (σ * D) (G σ)) (σ : ℕ) (hσ : 1 ≤ σ) (L : ℕ) :
    ∀ k (H : List Update) (ℓ : List ℕ), WellFormed H → HasWidth (w + 1) H → layer H = {ℓ} →
      ℓ.length + k * (σ * D) = L →
      ∀ us t, Adv.Path (stage3 G σ k ℓ) us t →
        BRun (w + 1) L H us ∧ layer (H ++ us) = {t} ∧ t.length = L := by
  intro k
  induction k with
  | zero =>
    intro H ℓ hH hW hl hL us t hp
    simp only [stage3] at hp
    cases hp
    refine ⟨BRun_nil hH hW (by rw [hl]; simp; omega), by simpa using hl, by simpa using hL⟩
  | succ k ih =>
    intro H ℓ hH hW hl hL us t hp
    simp only [stage3] at hp
    obtain ⟨u1, ℓ', u2, hp1, hp2, rfl⟩ := Adv.path_bind _ _ _ _ hp
    obtain ⟨vs, t', hv, rfl, rfl⟩ := Adv.path_embed _ _ _ _ hp1
    obtain ⟨b1, b2, b3⟩ := BRun_window w (w + 1) L H hH hW ℓ ∅ (by rw [hl]; rfl) (by simp)
      (by simp) (by simp) (σ * D) (by rw [← hL, add_mul, one_mul]; omega) vs t' (hGood σ hσ vs t' hv)
    obtain ⟨c1, c2, c3⟩ := ih _ _ b1.1 b1.2.1 (by rw [b2]; rfl) (by rw [b3, ← hL, add_mul, one_mul]; omega) u2 t hp2
    refine ⟨BRun_append b1 c1, by simpa using c2, c3⟩
theorem path_stage2 (w : ℕ) (D : ℕ) (G : ℕ → Adv (List ℕ))
    (hGood : ∀ σ : ℕ, 1 ≤ σ → Good w (σ * D) (G σ)) (hw : 1 ≤ w) (σ : ℕ) (hσ : 1 ≤ σ)
    (m A0 : ℕ) :
    ∀ r nL nR, nL + nR + r = m → ∀ (H : List Update) (a b : List ℕ),
      WellFormed H → HasWidth (w + 1) H → layer H = {a, b} →
      a.head? = some 0 → b.head? = some 1 →
      a.length = A0 + nL * (σ * D) → b.length = A0 + nR * (σ * D) →
      ∀ us t, Adv.Path (stage2 G σ m r a b nL nR) us t →
        BRun (w + 1) (A0 + 2 * m * (σ * D)) H us ∧ layer (H ++ us) = {t} ∧
          t.length = A0 + 2 * m * (σ * D) := by
  set L := A0 + 2 * m * (σ * D)
  intro r
  induction r with
  | zero =>
    intro nL nR hm H a b hH hW hl ha hb hla hlb us t hp
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have kill : ∀ (x y : List ℕ) (k : ℕ), layer H = {x, y} → x ≠ y → x.length ≤ L →
        y.length + k * (σ * D) = L → ∀ us t, Adv.Path (Adv.emit (x, 0) (stage3 G σ k y)) us t →
        BRun (w + 1) L H us ∧ layer (H ++ us) = {t} ∧ t.length = L := by
      intro x y k hlxy hxy hxL hyL us t hp
      cases hp with
      | emit _ hp' =>
        have hl' : layer (H ++ [(x, 0)]) = {y} := by
          rw [layer_snoc, hlxy]
          ext v; simp [applyUpdate]
          rintro rfl; exact fun h => hxy h.symm
        have hw' : WellFormed (H ++ [(x, 0)]) := by
          rw [wf_snoc]; refine ⟨hH, by rw [hlxy]; simp, by rw [hl']; simp⟩
        have hwi' : HasWidth (w + 1) (H ++ [(x, 0)]) := by
          rw [width_snoc]; refine ⟨hW, by rw [hl']; simp⟩
        have hyL' : y.length ≤ L := by omega
        have b1 : BRun (w + 1) L H [(x, 0)] := by
          refine ⟨hw', hwi', ?_⟩
          intro p hp v hv
          rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
          · simp only [List.append_nil] at hv; rw [hlxy] at hv
            simp at hv; rcases hv with rfl | rfl
            · exact hxL
            · exact hyL'
          · rw [List.prefix_nil.mp hq] at hv; rw [hl'] at hv; simp at hv; rw [hv]; exact hyL'
        obtain ⟨c1, c2, c3⟩ := path_stage3 w D G hGood σ hσ L k _ y hw' hwi' hl' hyL _ _ hp'
        exact ⟨by simpa using BRun_append b1 c1, by simpa using c2, c3⟩
    simp only [stage2] at hp
    split_ifs at hp with hn
    · refine kill a b (2 * m - nR) hl hab ?_ ?_ us t hp
      · rw [hla]; have := Nat.mul_le_mul (show nL ≤ 2 * m by omega) (le_refl (σ * D)); simp only [L]; omega
      · rw [hlb]; simp only [L]
        have : nR + (2 * m - nR) = 2 * m := by omega
        rw [add_assoc, ← add_mul, this]
    · refine kill b a (2 * m - nL) (by rw [hl, Finset.pair_comm]) hab.symm ?_ ?_ us t hp
      · rw [hlb]; have := Nat.mul_le_mul (show nR ≤ 2 * m by omega) (le_refl (σ * D)); simp only [L]; omega
      · rw [hla]; simp only [L]
        have : nL + (2 * m - nL) = 2 * m := by omega
        rw [add_assoc, ← add_mul, this]
  | succ r ih =>
    intro nL nR hm H a b hH hW hl ha hb hla hlb us t hp
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have ha0 : a ≠ [] := by intro e; rw [e] at ha; simp at ha
    have hb0 : b ≠ [] := by intro e; rw [e] at hb; simp at hb
    simp only [stage2] at hp
    cases hp with
    | unif i hp =>
      by_cases hi : i = 0
      · subst hi
        simp only [if_pos rfl] at hp
        obtain ⟨u1, a', u2, hp1, hp2, rfl⟩ := Adv.path_bind _ _ _ _ hp
        obtain ⟨vs, t', hv, rfl, rfl⟩ := Adv.path_embed _ _ _ _ hp1
        obtain ⟨b1, b2, b3⟩ := BRun_window w (w + 1) L H hH hW a {b} (by rw [hl])
          (by simp [hab]) (by simp; omega) (by intro x hx; simp at hx; subst hx; rw [hlb]; have := Nat.mul_le_mul (show nR ≤ 2 * m by omega) (le_refl (σ * D)); simp only [L]; omega)
          (σ * D) (by rw [hla]; have := Nat.mul_le_mul (show nL + 1 ≤ 2 * m by omega) (le_refl (σ * D)); rw [add_mul, one_mul] at this; simp only [L]; omega) vs t' (hGood σ hσ vs t' hv)
        obtain ⟨c1, c2, c3⟩ := ih (nL + 1) nR (by omega) _ _ _ b1.1 b1.2.1 (by rw [b2])
          (by rw [head_append ha0, ha]) hb (by rw [b3, hla]; ring) hlb u2 t hp2
        exact ⟨BRun_append b1 c1, by simpa using c2, c3⟩
      · simp only [if_neg hi] at hp
        obtain ⟨u1, b', u2, hp1, hp2, rfl⟩ := Adv.path_bind _ _ _ _ hp
        obtain ⟨vs, t', hv, rfl, rfl⟩ := Adv.path_embed _ _ _ _ hp1
        obtain ⟨b1, b2, b3⟩ := BRun_window w (w + 1) L H hH hW b {a}
          (by rw [hl, Finset.pair_comm]) (by simp [hab.symm]) (by simp; omega)
          (by intro x hx; simp at hx; subst hx; rw [hla]; have := Nat.mul_le_mul (show nL ≤ 2 * m by omega) (le_refl (σ * D)); simp only [L]; omega)
          (σ * D) (by rw [hlb]; have := Nat.mul_le_mul (show nR + 1 ≤ 2 * m by omega) (le_refl (σ * D)); rw [add_mul, one_mul] at this; simp only [L]; omega) vs t' (hGood σ hσ vs t' hv)
        obtain ⟨c1, c2, c3⟩ := ih nL (nR + 1) (by omega) _ _ _ b1.1 b1.2.1
          (by rw [b2, Finset.pair_comm]) ha (by rw [head_append hb0, hb]) hla
          (by rw [b3, hlb]; ring) u2 t hp2
        exact ⟨BRun_append b1 c1, by simpa using c2, c3⟩
theorem path_stage1 (w : ℕ) (D : ℕ) (G : ℕ → Adv (List ℕ))
    (hGood : ∀ σ : ℕ, 1 ≤ σ → Good w (σ * D) (G σ)) (hw : 1 ≤ w) (σ : ℕ) (hσ : 1 ≤ σ)
    (L : ℕ) :
    ∀ n (H : List Update) (a b : List ℕ),
      WellFormed H → HasWidth (w + 1) H → layer H = {a, b} →
      a.head? = some 0 → b.head? = some 1 → a.length = b.length →
      a.length + n * (σ * D) ≤ L →
      ∀ us p, Adv.Path (stage1 G σ n a b) us p →
        BRun (w + 1) L H us ∧ layer (H ++ us) = {p.1, p.2} ∧ p.1.head? = some 0 ∧
          p.2.head? = some 1 ∧ p.1.length = a.length + n * (σ * D) ∧
          p.2.length = b.length + n * (σ * D) := by
  intro n
  induction n with
  | zero =>
    intro H a b hH hW hl ha hb hab hL us p hp
    simp only [stage1] at hp
    cases hp
    refine ⟨BRun_nil hH hW (by rw [hl]; intro v hv; simp at hv; rcases hv with rfl | rfl <;> simp at hL <;> omega), by simpa using hl,
      ha, hb, by simp, by simp⟩
  | succ n ih =>
    intro H a b hH hW hl ha hb hab_len hL us p hp
    have hL' : a.length + n * (σ * D) + σ * D ≤ L := by rw [add_mul, one_mul] at hL; omega
    have hab : a ≠ b := by intro e; rw [e] at ha; rw [ha] at hb; simp at hb
    have ha0 : a ≠ [] := by intro e; rw [e] at ha; simp at ha
    have hb0 : b ≠ [] := by intro e; rw [e] at hb; simp at hb
    simp only [stage1] at hp
    obtain ⟨u1, a', u2, hp1, hp2, rfl⟩ := Adv.path_bind _ _ _ _ hp
    obtain ⟨vs, t', hv, rfl, rfl⟩ := Adv.path_embed _ _ _ _ hp1
    obtain ⟨u3, b', u4, hp3, hp4, rfl⟩ := Adv.path_bind _ _ _ _ hp2
    obtain ⟨vs', t'', hv', rfl, rfl⟩ := Adv.path_embed _ _ _ _ hp3
    obtain ⟨b1, b2, b3⟩ := BRun_window w (w + 1) L H hH hW a {b} (by rw [hl])
      (by simp [hab]) (by simp; omega) (by intro x hx; simp at hx; subst hx; omega)
      (σ * D) (by omega) vs t' (hGood σ hσ vs t' hv)
    have hab' : a ++ t' ≠ b := by
      intro e; have := congrArg List.head? e; rw [head_append ha0, ha, hb] at this; simp at this
    obtain ⟨c1, c2, c3⟩ := BRun_window w (w + 1) L _ b1.1 b1.2.1 b {a ++ t'}
      (by rw [b2, Finset.pair_comm]) (by simp [hab'.symm]) (by simp; omega)
      (by intro x hx; simp at hx; subst hx; rw [b3]; omega)
      (σ * D) (by omega) vs' t'' (hGood σ hσ vs' t'' hv')
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := ih _ (a ++ t') (b ++ t'') c1.1 c1.2.1
      (by rw [c2, Finset.pair_comm]) (by rw [head_append ha0, ha]) (by rw [head_append hb0, hb])
      (by rw [b3, c3, hab_len]) (by rw [b3]; omega) u4 p hp4
    refine ⟨BRun_append b1 (BRun_append c1 (by simpa using d1)), by simpa using d2, d3, d4,
      by rw [d5, b3]; ring, by rw [d6, c3]; ring⟩
end CollectiveTreeExploration.Async.LB.BCR
namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
open Classical
theorem chainList_prefix' (ℓ : List ℕ) (n : ℕ) (p : List Update) (hp : p <+: chainList ℓ n) :
    ∃ i ≤ n, p = chainList ℓ i := by
  refine ⟨p.length, ?_, ?_⟩
  · have := hp.length_le; simpa [chainList] using this
  · rw [List.prefix_iff_eq_take.mp hp]
    simp only [chainList, ← List.map_take, List.take_range]
    have : min p.length n = p.length := by
      have := hp.length_le; simp [chainList] at this; omega
    rw [this]
    simp
theorem BRun_chain (W L : ℕ) (H : List Update) (ℓ : List ℕ) (hH : WellFormed H)
    (hW : HasWidth W H) (hℓ : ℓ ∈ layer H) (hHL : ∀ v ∈ layer H, v.length ≤ L) (n : ℕ)
    (hn : ℓ.length + n ≤ L) : BRun W L H (chainList ℓ n) := by
  refine ⟨wf_chain H ℓ hH hℓ n, width_chain W H ℓ hH hW hℓ n, ?_⟩
  intro p hp v hv
  obtain ⟨i, hi, rfl⟩ := chainList_prefix' ℓ n p hp
  rw [layer_chain H ℓ (AC_layer H hH) hℓ, Finset.mem_insert] at hv
  rcases hv with rfl | hv
  · simp; omega
  · exact hHL v (Finset.mem_of_mem_erase hv)
theorem good_succ' (w : ℕ) (D : ℕ) (G : ℕ → Adv (List ℕ))
    (hGood : ∀ σ : ℕ, 1 ≤ σ → Good w (σ * D) (G σ)) (hw : 1 ≤ w) (m e : ℕ) (hm : 1 ≤ m)
    (s : ℕ) (hs : 1 ≤ s) :
    Good (w + 1) (s * (1 + e + 3 * (m * m) * D)) (genSucc G m e s) := by
  set L := s * (1 + e + 3 * (m * m) * D)
  set n0 := s * (1 + e) - 1
  have hn0 : 1 + n0 = s * (1 + e) := by
    have : 1 ≤ s * (1 + e) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hL : L = s * (1 + e) + m * m * (s * D) + 2 * m * (s * m * D) := by simp only [L]; ring
  intro us t hp
  unfold genSucc at hp
  cases hp with
  | emit _ hp =>
    obtain ⟨u1, a, rest1, hp1, hp2, rfl⟩ := Adv.path_bind _ _ _ _ hp
    obtain ⟨rfl, rfl⟩ := path_chain _ _ _ _ hp1
    obtain ⟨u2, b, rest2, hp3, hp4, rfl⟩ := Adv.path_bind _ _ _ _ hp2
    obtain ⟨rfl, rfl⟩ := path_chain _ _ _ _ hp3
    obtain ⟨u3, p, u4, hp5, hp6, rfl⟩ := Adv.path_bind _ _ _ _ hp4
    have hf : WellFormed [([], 2)] := by
      rw [show [([], 2)] = ([] : List Update) ++ [([], 2)] from rfl, wf_snoc]
      refine ⟨wf_nil, by simp [layer_nil], ?_⟩
      simp only [List.nil_append]; rw [layer_fork]; simp
    have hfw : HasWidth (w + 1) [([], 2)] := by
      rw [show [([], 2)] = ([] : List Update) ++ [([], 2)] from rfl, width_snoc]
      refine ⟨width_nil _ (by omega), ?_⟩
      simp only [List.nil_append]; rw [layer_fork]
      rw [Finset.card_pair (by simp)]; omega
    have hL1 : 1 ≤ L := by rw [hL]; omega
    have b0 : BRun (w + 1) L [] [([], 2)] := by
      refine ⟨by simpa using hf, by simpa using hfw, ?_⟩
      intro p hp v hv
      rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
      · simp [layer_nil] at hv; subst hv; simp
      · rw [List.prefix_nil.mp hq] at hv; simp only [List.nil_append] at hv
        rw [layer_fork] at hv; simp at hv; rcases hv with rfl | rfl <;> simpa using hL1
    have h0 : [0] ∈ layer [([], 2)] := by rw [layer_fork]; simp
    have hfL : ∀ v ∈ layer [([], 2)], v.length ≤ L := by
      rw [layer_fork]; intro v hv; simp at hv; rcases hv with rfl | rfl <;> simpa using hL1
    have hcL : 1 + n0 ≤ L := by rw [hn0, hL]; omega
    have b1 := BRun_chain (w + 1) L [([], 2)] [0] hf hfw h0 hfL n0 (by simpa using hcL)
    obtain ⟨hH0, hWH0, hl0⟩ := H0_props w hw n0
    have w1 := wf_chain _ _ hf h0 n0
    have ww1 := width_chain (w + 1) _ _ hf hfw h0 n0
    have l1 := layer_chain [([], 2)] [0] (AC_layer _ hf) h0 n0
    rw [layer_fork] at l1
    have h1 : [1] ∈ layer ([([], 2)] ++ chainList [0] n0) := by rw [l1]; simp
    have hl1L : ∀ v ∈ layer ([([], 2)] ++ chainList [0] n0), v.length ≤ L := by
      rw [l1]; intro v hv; simp at hv
      rcases hv with rfl | ⟨-, rfl | rfl⟩ <;> simp <;> omega
    have b2 := BRun_chain (w + 1) L _ [1] w1 ww1 h1 hl1L n0 (by simpa using hcL)
    have hH0' : [([], 2)] ++ chainList [0] n0 ++ chainList [1] n0 = H0 n0 := rfl
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := path_stage1 w D G hGood hw s hs L (m * m) (H0 n0)
      ([0] ++ List.replicate n0 0) ([1] ++ List.replicate n0 0) hH0 hWH0 hl0 (by simp)
      (by simp) (by simp) (by simp; rw [hL]; nlinarith) u3 p hp5
    obtain ⟨d1, d2, d3⟩ := path_stage2 w D G hGood hw (s * m)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) m
      (1 + n0 + m * m * (s * D)) m 0 0 (by simp) _ p.1 p.2 c1.1 c1.2.1 c2 c3 c4
      (by rw [c5]; simp; omega) (by rw [c6]; simp; omega) u4 t hp6
    have hfin : 1 + n0 + m * m * (s * D) + 2 * m * (s * m * D) = L := by rw [hL, hn0]
    rw [hfin] at d1 d3
    have bA : BRun (w + 1) L [] (H0 n0) := BRun_append (BRun_append b0 b1) b2
    have bB : BRun (w + 1) L [] (H0 n0 ++ u3 ++ u4) := BRun_append (BRun_append bA c1) d1
    have e1 : H0 n0 ++ u3 ++ u4 = ([], 2) :: (chainList [0] n0 ++ (chainList [1] n0 ++ (u3 ++ u4))) := by
      simp [H0]
    rw [e1] at bB d2
    obtain ⟨a1, a2, a3⟩ := bB
    exact ⟨by simpa using a1, by simpa using a2, d2, d3, fun q hq v hv => a3 q (by simpa using hq) v (by simpa using hv)⟩
end CollectiveTreeExploration.Async.LB.BCR


namespace CollectiveTreeExploration.Async.LB.BCR
theorem hard_succ' (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hw : 1 ≤ w) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    Hard (w + 1) (Cnext C D) (Dnext C D) (genSucc G (mOf C) (eOf C D)) := by
  intro s hs
  have hm1 : 1 ≤ mOf C := by unfold mOf; omega
  have hmC : C ≤ (mOf C : ℝ) := by
    unfold mOf; push_cast
    have := Nat.le_ceil C; linarith
  have heC : C * D ≤ (eOf C D : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · exact good_succ' w D G (fun σ hσ => (hG σ hσ).1) hw (mOf C) (eOf C D) hm1 s hs
  · intro y hy
    exact succ_lower_gen w C D G hG hw (by linarith) (mOf C) (eOf C D) hm1 hmC heC s hs y hy _
      (Cnext_mul C D s)
end CollectiveTreeExploration.Async.LB.BCR


open CollectiveTreeExploration.Async.LB CollectiveTreeExploration.Async.LB.BCR in
theorem solution (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hw : 1 ≤ w) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    Hard (w + 1) (Cnext C D) (Dnext C D) (genSucc G (mOf C) (eOf C D)) :=
  hard_succ' w C D G hG hw hC hD
