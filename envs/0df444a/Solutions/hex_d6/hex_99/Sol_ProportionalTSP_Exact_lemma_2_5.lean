-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:49:10.795648+00:00
-- url     : https://prove2.me/submissions/866d14dc-6f88-43b6-89b6-a38f9595b29c

import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
section
namespace PTSP.L25
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem finRotate_val (t : ℕ) (i : Fin t) : ((finRotate t) i).val = (i.val + 1) % t := by
  rw [finRotate_apply]; simp [Fin.val_add]
theorem adj_isLeft {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {x y : Vertex m k}
    (h : (tightGraph w a).Adj x y) : y.isLeft = !x.isLeft := by
  cases x <;> cases y <;> simp_all [tightGraph]
theorem isLeft_getVert {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {l0 : Fin m}
    (c : (tightGraph w a).Walk (Sum.inl l0) (Sum.inl l0)) :
    ∀ i, i ≤ c.length → (c.getVert i).isLeft = decide (i % 2 = 0) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [adj_isLeft (c.adj_getVert_succ (by omega)), ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : (i + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (i + 1) % 2 = 0 := by omega
      simp [h, this]
theorem tight_eq {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {l l' : Fin m} {r : Fin k}
    (h1 : (tightGraph w a).Adj (Sum.inl l) (Sum.inr r))
    (h2 : (tightGraph w a).Adj (Sum.inr r) (Sum.inl l')) :
    w l r - w l' r = a l' - a l := by
  simp only [tightGraph, TightEdge] at h1 h2
  have := h1.2 l' (Finset.mem_univ _)
  have := h2.2 l (Finset.mem_univ _)
  linarith
theorem no_cycle_inl {w : Fin m → Fin k → ℝ} (hw : Generic w) (a : Fin m → ℝ) (hk : 1 ≤ k)
    [NeZero m] {l0 : Fin m}
    (c : (tightGraph w a).Walk (Sum.inl l0) (Sum.inl l0)) (hc : c.IsCycle) : False := by
  set n := c.length with hn
  have h3 := hc.three_le_length
  have hpar := isLeft_getVert c
  have hev : n % 2 = 0 := by
    have := hpar n le_rfl
    rw [hn, c.getVert_length] at this
    simpa using this.symm
  obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
  have ht2 : 2 ≤ t := by omega
  let fl : Vertex m k → Fin m := Sum.elim id (fun _ => 0)
  let fr : Vertex m k → Fin k := Sum.elim (fun _ => ⟨0, hk⟩) id
  have hL : ∀ j, j ≤ n → j % 2 = 0 → c.getVert j = Sum.inl (fl (c.getVert j)) := by
    intro j hj he
    have := hpar j hj
    rcases hv : c.getVert j with x | x
    · rfl
    · rw [hv] at this; simp [he] at this
  have hR : ∀ j, j ≤ n → j % 2 = 1 → c.getVert j = Sum.inr (fr (c.getVert j)) := by
    intro j hj he
    have := hpar j hj
    rcases hv : c.getVert j with x | x
    · rw [hv] at this; simp [he] at this
    · rfl
  let ls : Fin t → Fin m := fun i => fl (c.getVert (2 * i.val))
  let rs : Fin t → Fin k := fun i => fr (c.getVert (2 * i.val + 1))
  have hinj := hc.getVert_injOn'
  have hls : Function.Injective ls := by
    intro i j hij
    have e : c.getVert (2 * i.val) = c.getVert (2 * j.val) := by
      rw [hL (2 * i.val) (by omega) (by omega), hL (2 * j.val) (by omega) (by omega)]
      exact congrArg Sum.inl hij
    have := hinj (show 2 * i.val ≤ c.length - 1 by omega)
      (show 2 * j.val ≤ c.length - 1 by omega) e
    exact Fin.ext (by omega)
  have hrs : Function.Injective rs := by
    intro i j hij
    have e : c.getVert (2 * i.val + 1) = c.getVert (2 * j.val + 1) := by
      rw [hR (2 * i.val + 1) (by omega) (by omega), hR (2 * j.val + 1) (by omega) (by omega)]
      exact congrArg Sum.inr hij
    have := hinj (show 2 * i.val + 1 ≤ c.length - 1 by omega)
      (show 2 * j.val + 1 ≤ c.length - 1 by omega) e
    exact Fin.ext (by omega)
  apply hw t ht2 ls rs hls hrs
  have key : ∀ i : Fin t, w (ls i) (rs i) - w (ls (finRotate t i)) (rs i)
      = a (ls (finRotate t i)) - a (ls i) := by
    intro i
    have hnext : c.getVert (2 * (finRotate t i).val) = c.getVert (2 * i.val + 2) := by
      rw [finRotate_val]
      by_cases hlast : i.val + 1 = t
      · rw [hlast, Nat.mod_self, show 2 * i.val + 2 = c.length by omega, c.getVert_length,
          Nat.mul_zero, c.getVert_zero]
      · rw [Nat.mod_eq_of_lt (by omega)]; ring_nf
    apply tight_eq (r := rs i)
    · have := c.adj_getVert_succ (i := 2 * i.val) (by omega)
      rwa [hL (2 * i.val) (by omega) (by omega), hR (2 * i.val + 1) (by omega) (by omega)]
        at this
    · have := c.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
      rw [hR (2 * i.val + 1) (by omega) (by omega), show 2 * i.val + 1 + 1 = 2 * i.val + 2 by ring,
        ← hnext, hL (2 * (finRotate t i).val) (by omega) (by omega)] at this
      exact this
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate t) (fun i => a (ls i)), sub_self]
theorem main {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ) :
    (tightGraph w a).IsAcyclic := by
  intro v c hc
  rcases v with l0 | r0
  · exact no_cycle_inl hw a hk c hc
  · have hadj := c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
    rw [c.getVert_zero] at hadj
    obtain ⟨l, hl⟩ : ∃ l, c.getVert (0 + 1) = Sum.inl l := by
      rcases hv : c.getVert (0 + 1) with x | x
      · exact ⟨x, rfl⟩
      · rw [hv] at hadj; simp [tightGraph] at hadj
    have hmem : Sum.inl l ∈ c.support := hl ▸ c.getVert_mem_support _
    exact no_cycle_inl hw a hk (c.rotate _ hmem) (hc.rotate hmem)
end PTSP.L25

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ) :
    (tightGraph w a).IsAcyclic := PTSP.L25.main hk hkm w hw a

