-- Prove2me | solution 1 for CollectiveTreeExploration.Async.LB.BCR.hard_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:19.101237+00:00
-- url     : https://prove2.me/submissions/44704048-f25f-4539-b5fe-87f633896bbf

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
theorem cost_snoc (x : FracAlg) (h : List Update) (u : Update) :
    cost x (h ++ [u]) = cost x h + transport (layer h ∪ layer (h ++ [u])) (x h) (x (h ++ [u])) := by
  unfold cost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · rw [List.take_append_of_le_length (le_refl _), List.take_length]
    rw [List.take_of_length_le (by simp)]
theorem pathsum_snoc (c : List Update → Update → ℝ) (H us : List Update) (u : Update) :
    pathsum c H (us ++ [u]) = pathsum c H us + c (H ++ us) u := by
  rw [pathsum_append]; simp [pathsum]
theorem tau_feasible {w : ℕ} {z : FracAlg} (hz : FeasibleW w z) {h : List Update}
    (hw : WellFormed h) (hwi : HasWidth w h) : tau z h = 1 := by
  exact (hz h hw hwi).2.2
theorem pathsum_eq_cost {w : ℕ} {z : FracAlg} (hz : FeasibleW w z) (P : ℝ) (us : List Update)
    (hw : WellFormed us) (hwi : HasWidth w us) :
    ∀ p, p <+: us → pathsum (scost P z) [] p = cost z p := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; simp [pathsum, cost]
  | append_singleton p u ih =>
    intro hp
    have hp' : p <+: us := (List.prefix_append _ _).trans hp
    rw [pathsum_snoc, ih hp', cost_snoc]
    simp only [List.nil_append, scost]
    rw [tau_feasible hz (wf_of_prefix hw hp) (width_of_prefix hwi hp),
      tau_feasible hz (wf_of_prefix hw hp') (width_of_prefix hwi hp')]
    simp
theorem depth_eq {w D : ℕ} {r : Adv (List ℕ)} (hr : Good w D r) {us : List Update} {t : List ℕ}
    (hp : Adv.Path r us t) : depth us = D := by
  obtain ⟨-, -, hl, ht, hall⟩ := hr us t hp
  unfold depth
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    simp only [treeNodes, Finset.mem_biUnion, Finset.mem_range] at hu
    obtain ⟨i, hi, hu⟩ := hu
    rw [mem_ancestors] at hu
    obtain ⟨v, hv, huv⟩ := hu
    have := hall _ (List.take_prefix i us) v hv
    exact huv.length_le.trans this
  · rw [← ht]
    apply Finset.le_sup (f := List.length)
    simp only [treeNodes, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨us.length, by omega, ?_⟩
    rw [List.take_length, mem_ancestors]
    exact ⟨t, by rw [hl]; simp, List.prefix_refl _⟩
theorem hard_competitive' (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hD : 1 ≤ D) (z : FracAlg) (hz : FeasibleW w z) (Cc : ℝ) (hc : Competitive w Cc z) :
    C ≤ Cc := by
  obtain ⟨hgood, hlow⟩ := hG 1 le_rfl
  have hsub : SubFeas w z := by
    intro h hw hwi
    obtain ⟨h1, h2, h3⟩ := hz h hw hwi
    exact ⟨h1, h2, le_of_eq h3⟩
  have hl := hlow z hsub
  obtain ⟨us0, t0, hp0⟩ := Adv.exists_path (G 1)
  obtain ⟨-, hwi0, -⟩ := hgood us0 t0 hp0
  have hw1 : 1 ≤ w := by
    have := hwi0 [] List.nil_prefix
    simpa [layer_nil] using this
  have ht : tau z [] = 1 := tau_feasible hz wf_nil (width_nil w hw1)
  rw [ht, mul_one] at hl
  set P := C * ((1 * D : ℕ) : ℝ)
  have hup : Adv.E (scost P z) (fun _ _ => 0) (G 1) [] ≤
      Adv.E (fun _ _ => 0) (fun _ _ => Cc * (D : ℝ)) (G 1) [] := by
    apply Adv.E_le_of_path
    intro us t hp
    obtain ⟨hw, hwi, -⟩ := hgood us t hp
    have e1 : pathsum (scost P z) [] us = cost z us :=
      pathsum_eq_cost hz P us hw hwi us (List.prefix_refl _)
    have e2 : pathsum (fun _ _ => (0 : ℝ)) [] us = 0 := by
      clear e1 hp hw hwi
      generalize ([] : List Update) = H
      induction us generalizing H with
      | nil => simp [pathsum]
      | cons u us ih => simp [pathsum, ih]
    have hd := depth_eq hgood hp
    simp only [one_mul] at hd
    have := hc us hw hwi
    rw [hd] at this
    rw [e1, e2]; simpa using this
  rw [Adv.E_const] at hup
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have : C * D ≤ Cc * D := by
    have := hl.trans hup
    simpa [P] using this
  exact le_of_mul_le_mul_right this hDr
end CollectiveTreeExploration.Async.LB.BCR


open CollectiveTreeExploration.Async.LB CollectiveTreeExploration.Async.LB.BCR in
theorem solution (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hD : 1 ≤ D) (z : FracAlg) (hz : FeasibleW w z) (Cc : ℝ) (hc : Competitive w Cc z) :
    C ≤ Cc := hard_competitive' w C D G hG hD z hz Cc hc
