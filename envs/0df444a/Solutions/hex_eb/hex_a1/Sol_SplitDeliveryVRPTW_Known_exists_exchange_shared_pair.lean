-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_exchange_shared_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:40.528581+00:00
-- url     : https://prove2.me/submissions/6b4059f3-3825-48db-ab31-2471c217570d

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_55.hex_40.Thm_SplitDeliveryVRPTW_Known_exists_route_drop_zero_visit

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

theorem sum_two_change (s : Finset ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (F G : ℕ → ℝ) (hrest : ∀ k, k ≠ a → k ≠ b → F k = G k) :
    ∑ k ∈ s, F k = ∑ k ∈ s, G k + (F a - G a) + (F b - G b) := by
  have h : ∑ k ∈ s, (F k - G k) = (F a - G a) + (F b - G b) :=
    Finset.sum_eq_add_of_mem a b ha hb hab (fun c _ hc => by rw [hrest c hc.1 hc.2, sub_self])
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem sum_update_two {m : ℕ} (F : Fin m → Route I) (a b : Fin m) (hab : a ≠ b)
    (ra rb : Route I) (g : Route I → ℝ) :
    ∑ x, g (Function.update (Function.update F a ra) b rb x) =
      ∑ x, g (F x) + (g ra - g (F a)) + (g rb - g (F b)) := by
  have h : ∑ x, (g (Function.update (Function.update F a ra) b rb x) - g (F x)) =
      (g ra - g (F a)) + (g rb - g (F b)) := by
    rw [Fintype.sum_eq_add a b hab (fun x hx => by
      rw [Function.update_of_ne hx.2, Function.update_of_ne hx.1, sub_self])]
    simp [Function.update_of_ne hab]
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- Shift `δ` units of a route's delivery from visit `x` to visit `y`. -/
theorem Route.exists_shiftQty (r : Route I) (x y : ℕ) (hx : x < r.visits.length)
    (hy : y < r.visits.length) (hxy : x ≠ y) (δ : ℝ) (hδ : 0 ≤ δ) (hδx : δ ≤ r.qty x) :
    ∃ r' : Route I, r'.visits = r.visits ∧ r'.qty x = r.qty x - δ ∧ r'.cost = r.cost ∧
      ∀ i, r'.delivered i = r.delivered i - (if r.visits[x] = i then δ else 0) +
        (if r.visits[y] = i then δ else 0) := by
  let q : ℕ → ℝ := fun k => if k = x then r.qty x - δ else if k = y then r.qty y + δ else r.qty k
  have hqx : q x = r.qty x - δ := by simp [q]
  have hqy : q y = r.qty y + δ := by simp [q, Ne.symm hxy]
  have hrest : ∀ k, k ≠ x → k ≠ y → q k = r.qty k := fun k h1 h2 => by simp [q, h1, h2]
  have hmx : x ∈ Finset.range r.visits.length := Finset.mem_range.2 hx
  have hmy : y ∈ Finset.range r.visits.length := Finset.mem_range.2 hy
  refine ⟨Route.mk r.visits q r.time r.arcs_ok r.window_ok r.travel_ok ?_ ?_, rfl, hqx, rfl, ?_⟩
  · intro k hk
    by_cases h1 : k = x
    · rw [h1, hqx]; linarith
    · by_cases h2 : k = y
      · rw [h2, hqy]; have := r.qty_nonneg y hy; linarith
      · rw [hrest k h1 h2]; exact r.qty_nonneg k hk
  · rw [sum_two_change _ x y hmx hmy hxy q r.qty hrest, hqx, hqy]
    have := r.capacity_ok
    linarith
  · intro i
    show ∑ k ∈ Finset.range r.visits.length, (if r.visits[k]? = some i then q k else 0) = _
    rw [sum_two_change _ x y hmx hmy hxy _ (fun k => if r.visits[k]? = some i then r.qty k else 0)
      (fun k h1 h2 => by simp only [hrest k h1 h2])]
    simp only [hqx, hqy, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
      Option.some.injEq]
    unfold Route.delivered
    split_ifs <;> ring

theorem exists_index_of_mem {α : Type*} {l : List α} {x : α} (h : x ∈ l) :
    ∃ k, ∃ hk : k < l.length, l[k] = x := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem h
  exact ⟨k, hk, he⟩

/-- Theorem 1 move (Dror–Trudeau exchange): two distinct routes sharing two distinct
customers can be replaced, keeping feasibility, with no larger cost and fewer visits. -/
theorem exists_exchange_shared_pair (hTri : I.TriangleInequality) (S : Solution I)
    (hS : S.Feasible) (a b : Fin S.m) (hab : a ≠ b) (i j : Fin n) (hij : i ≠ j)
    (hia : i ∈ (S.routes a).visits) (hib : i ∈ (S.routes b).visits)
    (hja : j ∈ (S.routes a).visits) (hjb : j ∈ (S.routes b).visits) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by
  set ra := S.routes a with hra
  set rb := S.routes b with hrb
  obtain ⟨pa, hpa, hpa'⟩ := exists_index_of_mem hia
  obtain ⟨qa, hqa, hqa'⟩ := exists_index_of_mem hja
  obtain ⟨pb, hpb, hpb'⟩ := exists_index_of_mem hib
  obtain ⟨qb, hqb, hqb'⟩ := exists_index_of_mem hjb
  have hpqa : pa ≠ qa := fun h => hij (by subst h; rw [← hpa', ← hqa'])
  have hpqb : qb ≠ pb := fun h => hij (by subst h; rw [← hpb', ← hqb'])
  set δ := min (ra.qty pa) (rb.qty qb) with hδ
  have hδ0 : 0 ≤ δ := le_min (ra.qty_nonneg pa hpa) (rb.qty_nonneg qb hqb)
  obtain ⟨ra1, hva1, hqa1, hca1, hda1⟩ :=
    ra.exists_shiftQty pa qa hpa hqa hpqa δ hδ0 (min_le_left _ _)
  obtain ⟨rb1, hvb1, hqb1, hcb1, hdb1⟩ :=
    rb.exists_shiftQty qb pb hqb hpb hpqb δ hδ0 (min_le_right _ _)
  -- the combined replacement preserves total deliveries
  have key : ∀ (ra2 rb2 : Route I), (∀ c, ra2.delivered c = ra1.delivered c) →
      (∀ c, rb2.delivered c = rb1.delivered c) → ra2.cost ≤ ra1.cost → rb2.cost ≤ rb1.cost →
      ra2.visits.length + rb2.visits.length < ra.visits.length + rb.visits.length →
      ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by
    intro ra2 rb2 hda2 hdb2 hca2 hcb2 hl
    refine ⟨⟨S.m, Function.update (Function.update S.routes a ra2) b rb2⟩, ?_, ?_, ?_⟩
    · intro c
      have := hS c
      have e := sum_update_two S.routes a b hab ra2 rb2 (fun r : Route I => r.delivered c)
      beta_reduce at e
      show I.d c ≤ ∑ x, (Function.update (Function.update S.routes a ra2) b rb2 x).delivered c
      rw [e, hda2, hdb2, hda1, hdb1, hpa', hqa', hpb', hqb']
      simp only [← hra, ← hrb]
      split_ifs <;> linarith
    · have e := sum_update_two S.routes a b hab ra2 rb2 (fun r : Route I => r.cost)
      beta_reduce at e
      show ∑ x, (Function.update (Function.update S.routes a ra2) b rb2 x).cost ≤ S.cost
      rw [e]; unfold Solution.cost
      simp only [← hra, ← hrb]
      linarith
    · have : ((∑ f, (Function.update (Function.update S.routes a ra2) b rb2 f).visits.length : ℕ) : ℝ)
          < ((∑ f, (S.routes f).visits.length : ℕ) : ℝ) := by
        push_cast
        rw [sum_update_two S.routes a b hab ra2 rb2 (fun r => (r.visits.length : ℝ))]
        simp only [← hra, ← hrb]
        have : (ra2.visits.length : ℝ) + rb2.visits.length < ra.visits.length + rb.visits.length := by
          exact_mod_cast hl
        linarith
      exact_mod_cast this
  rcases le_total (ra.qty pa) (rb.qty qb) with hle | hle
  · -- visit `pa` of route `a` becomes empty
    have hz : ra1.qty pa = 0 := by rw [hqa1, hδ, min_eq_left hle, sub_self]
    obtain ⟨ra2, hl2, hd2, hc2, -⟩ := exists_route_drop_zero_visit hTri ra1 pa (by rw [hva1]; exact hpa) hz
    exact key ra2 rb1 hd2 (fun _ => rfl) hc2 le_rfl (by rw [hva1] at hl2; rw [hvb1]; omega)
  · have hz : rb1.qty qb = 0 := by rw [hqb1, hδ, min_eq_right hle, sub_self]
    obtain ⟨rb2, hl2, hd2, hc2, -⟩ := exists_route_drop_zero_visit hTri rb1 qb (by rw [hvb1]; exact hqb) hz
    exact key ra1 rb2 (fun _ => rfl) hd2 le_rfl hc2 (by rw [hvb1] at hl2; rw [hva1]; omega)

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) (a b : Fin S.m) (hab : a ≠ b) (i j : Fin n) (hij : i ≠ j)
    (hia : i ∈ (S.routes a).visits) (hib : i ∈ (S.routes b).visits)
    (hja : j ∈ (S.routes a).visits) (hjb : j ∈ (S.routes b).visits) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧
      (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) :=
  exists_exchange_shared_pair hTri S hS a b hab i j hij hia hib hja hjb
