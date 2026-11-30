-- Prove2me | solution 1 for SignFreeOracle.Separation.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:30.505357+00:00
-- url     : https://prove2.me/submissions/3ff15ba9-56d3-41cc-9ff6-a1a57e48f0b6

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments
import Theorems.hex_c6.hex_25.Thm_SignFreeOracle_Separation_lemma_5_1
import Theorems.hex_e5.hex_38.Thm_SignFreeOracle_Separation_Diag_yes_maxDegree

set_option autoImplicit false

namespace SignFreeOracle.Separation.PresCor

open QAlgorithms.Complexity SignFreeOracle.Separation DynOracleConn

variable {N : ℕ}

def queryList {R : Type} : List (Fin N) → (List (Fin N) → ProbeTree (Bool × Fin N) (Fin N) R) →
    ProbeTree (Bool × Fin N) (Fin N) R
  | [], k => k []
  | v :: vs, k => ProbeTree.probe (true, v) (fun a => queryList vs (fun as => k (a :: as)))

theorem queryList_spec {R : Type} (vs : List (Fin N))
    (k : List (Fin N) → ProbeTree (Bool × Fin N) (Fin N) R) (O : Bool × Fin N → Fin N) :
    (queryList vs k).run O = (k (vs.map fun v => O (true, v))).run O ∧
      (queryList vs k).cost O = vs.length + (k (vs.map fun v => O (true, v))).cost O := by
  induction vs generalizing k with
  | nil => simp [queryList]
  | cons v vs ih =>
    obtain ⟨h1, h2⟩ := ih (fun as => k (O (true, v) :: as))
    refine ⟨?_, ?_⟩
    · simp only [queryList, ProbeTree.run]; exact h1
    · simp only [queryList, ProbeTree.cost, ProbeTree.transcript, List.length_cons] at h2 ⊢
      rw [h2]; simp only [List.map_cons]; ring

noncomputable def nbrList (G : SimpleGraph (Fin N)) (u : Fin N) : List (Fin N) := by
  classical
  exact (Finset.univ.filter (G.Adj u)).sort (· ≤ ·)

noncomputable def simAns (x : Fin N) (i : ℕ) (ys : List (Fin N)) : Fin N :=
  (ys.toFinset.sort (· ≤ ·)).getD i x

noncomputable def sim (G : SimpleGraph (Fin N)) :
    ProbeTree (Fin N × ℕ) (Fin N) Bool → ProbeTree (Bool × Fin N) (Fin N) Bool
  | ProbeTree.done b => ProbeTree.done b
  | ProbeTree.probe q k => ProbeTree.probe (false, q.1) (fun u =>
      queryList (nbrList G u) (fun ys => sim G (k (simAns q.1 q.2 ys))))

noncomputable def simOracle (G : SimpleGraph (Fin N)) (O : Bool × Fin N → Fin N) (q : Fin N × ℕ) : Fin N :=
  simAns q.1 q.2 ((nbrList G (O (false, q.1))).map fun v => O (true, v))

theorem sim_spec (G : SimpleGraph (Fin N)) (d : ℕ) (hd : ∀ u, (nbrList G u).length ≤ d)
    (T : ProbeTree (Fin N × ℕ) (Fin N) Bool) (O : Bool × Fin N → Fin N) :
    (sim G T).run O = T.run (simOracle G O) ∧
      (sim G T).cost O ≤ (1 + d) * T.cost (simOracle G O) := by
  induction T with
  | done b => simp [sim, ProbeTree.run, ProbeTree.cost, ProbeTree.transcript]
  | probe q k ih =>
    obtain ⟨h1, h2⟩ := queryList_spec (nbrList G (O (false, q.1)))
      (fun ys => sim G (k (simAns q.1 q.2 ys))) O
    obtain ⟨i1, i2⟩ := ih (simOracle G O q)
    refine ⟨?_, ?_⟩
    · simp only [sim, ProbeTree.run]
      rw [h1]; exact i1
    · have hc : (sim G (ProbeTree.probe q k)).cost O =
          1 + (queryList (nbrList G (O (false, q.1))) (fun ys => sim G (k (simAns q.1 q.2 ys)))).cost O := by
        simp only [sim, ProbeTree.cost, ProbeTree.transcript, List.length_cons]; ring
      have hc2 : (ProbeTree.probe q k).cost (simOracle G O) = 1 + (k (simOracle G O q)).cost (simOracle G O) := by
        simp only [ProbeTree.cost, ProbeTree.transcript, List.length_cons]; ring
      rw [hc, h2, hc2]
      have := hd (O (false, q.1))
      have e : (sim G (k (simAns q.1 q.2 (List.map (fun v => O (true, v)) (nbrList G (O (false, q.1))))))).cost O
          = (sim G (k (simOracle G O q))).cost O := rfl
      rw [e]
      nlinarith

theorem simOracle_perm (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N)) :
    simOracle G (permutationAnswer π) = anyGraphQuery G π := by
  classical
  funext q
  obtain ⟨x, i⟩ := q
  unfold simOracle simAns anyGraphQuery
  simp only [permutationAnswer, if_true, Bool.false_eq_true, if_false]
  congr 2
  ext y
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold nbrList
  simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using hv
  · intro h; exact ⟨π.symm y, h, by simp⟩

noncomputable def simAlg (G : SimpleGraph (Fin N)) {I : Type} (A : RandomQuery (Fin N × ℕ) (Fin N) I) :
    RandomQuery (Bool × Fin N) (Fin N) I where
  coins := A.coins
  tree input r := sim G (A.tree input r)

theorem simAlg_accept (G : SimpleGraph (Fin N)) {I : Type} (A : RandomQuery (Fin N × ℕ) (Fin N) I)
    (d : ℕ) (hd : ∀ u, (nbrList G u).length ≤ d) (π : Equiv.Perm (Fin N)) (input : I) :
    (simAlg G A).accept (permutationAnswer π) input = A.accept (anyGraphQuery G π) input := by
  classical
  have hr : ∀ r : Bits (simAlg G A).coins,
      ((simAlg G A).tree input r).run (permutationAnswer π) = (A.tree input r).run (anyGraphQuery G π) := by
    intro r
    rw [← simOracle_perm]
    exact (sim_spec G d hd (A.tree input r) (permutationAnswer π)).1
  unfold RandomQuery.accept
  simp only [hr]
  rfl

theorem simAlg_budget (G : SimpleGraph (Fin N)) {I : Type} (A : RandomQuery (Fin N × ℕ) (Fin N) I)
    (d q : ℕ) (hd : ∀ u, (nbrList G u).length ≤ d) (hA : A.budget q) :
    (simAlg G A).budget ((1 + d) * q) := by
  intro input r O
  simp only [simAlg]
  exact (sim_spec G d hd (A.tree input r) O).2.trans (Nat.mul_le_mul_left _ (hA input r _))

theorem nbrList_length_le {V : ℕ} (G H : SimpleGraph (Fin V)) (hGH : ∀ u v, G.Adj u v → H.Adj u v)
    (u : Fin V) : (nbrList G u).length ≤ maxDegree H := by
  classical
  unfold nbrList
  rw [Finset.length_sort]
  have h1 : (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (H.Adj u)).card :=
    Finset.card_le_card (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hGH u v hv)
  have h2 : (Finset.univ.filter (H.Adj u)).card = Nat.card {w : Fin V // H.Adj u w} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 : Nat.card {w : Fin V // H.Adj u w} ≤ maxDegree H := by
    unfold maxDegree
    exact le_ciSup (f := fun v => Nat.card {w : Fin V // H.Adj v w}) (Set.finite_range _).bddAbove u
  omega

theorem bits_ge (n : ℕ) (h : Admissible n) : 4 ≤ bits n := by
  obtain ⟨h1, -, -, h4⟩ := h
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h1
  have hl : 1 ≤ logN n := by
    unfold logN
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hn
  have : (4 : ℝ) ≤ bits n := by
    rw [h4]
    have : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hn 3
      norm_num at this; linarith
    nlinarith
  exact_mod_cast this

end SignFreeOracle.Separation.PresCor

open QAlgorithms.Complexity SignFreeOracle.Separation SignFreeOracle.Separation.PresCor in
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (p t : ℕ) (w : Equiv.Perm (Fin (2 ^ bits n)) → Bits p) (γ : ℝ),
      1 ≤ t → 0 < γ → γ ≤ 1 →
      ∃ D : Bits p → PMF (PartialLabel (2 ^ bits n)), PresamplingGood w γ t D ∧
        ∀ (U : Set (Fin (2 ^ bits n))) (G : SimpleGraph (Fin (2 ^ bits n))),
          G = yesGraph n NB B ∨ G = noGraph n NB B U →
        ∀ (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n)) (Bits p)),
          A.budget q →
          |permMean (fun π => A.accept (anyGraphQuery G π) (w π)) -
            resampledMean w D (fun π input => A.accept (anyGraphQuery G π) input)| ≤
              2 * ((p : ℝ) + Real.logb 2 (1 / γ)) * (2 * n * q) / t + γ := by
  obtain ⟨n₀, hn₀⟩ := SignFreeOracle.Separation.Diag.yes_maxDegree
  refine ⟨n₀, ?_⟩
  intro n hn hadm NB B hB p t w γ ht hγ hγ1
  have hbits := bits_ge n hadm
  have hm : 16 ≤ 2 ^ bits n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ bits n := Nat.pow_le_pow_right (by norm_num) hbits
  obtain ⟨D, hD1, hD2⟩ := SignFreeOracle.Separation.lemma_5_1 (bits n) p t hm ht w γ hγ hγ1
  refine ⟨D, ⟨hD1, hD2⟩, ?_⟩
  intro U G hG q A hA
  have hdeg := hn₀ n hn hadm NB B hB
  have h1n : 1 < n := hadm.1
  have hsq : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hGY : ∀ u v, G.Adj u v → (yesGraph n NB B).Adj u v := by
    rcases hG with rfl | rfl
    · exact fun u v h => h
    · exact fun u v h => h.1
  have hd : ∀ u, (nbrList G u).length ≤ maxDegree (yesGraph n NB B) :=
    nbrList_length_le G _ hGY
  have hbud := simAlg_budget G A _ q hd hA
  have hq' : (1 + maxDegree (yesGraph n NB B)) * q ≤ 2 * n * q :=
    Nat.mul_le_mul_right _ (by omega)
  have hbound := hD2 _ (simAlg G A) hbud
  have e1 : (fun π => (simAlg G A).accept (permutationAnswer π) (w π)) =
      (fun π => A.accept (anyGraphQuery G π) (w π)) := by
    funext π; exact simAlg_accept G A _ hd π (w π)
  have e2 : (fun π input => (simAlg G A).accept (permutationAnswer π) input) =
      (fun π input => A.accept (anyGraphQuery G π) input) := by
    funext π input; exact simAlg_accept G A _ hd π input
  rw [e1, e2] at hbound
  refine hbound.trans ?_
  have hq'' : (((1 + maxDegree (yesGraph n NB B)) * q : ℕ) : ℝ) ≤ 2 * n * q := by exact_mod_cast hq'
  have hc : 0 ≤ 2 * ((p : ℝ) + Real.logb 2 (1 / γ)) := by
    have : 0 ≤ Real.logb 2 (1 / γ) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hγ]; linarith)
    positivity
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  gcongr
