-- Prove2me | solution 1 for RunwayCPS.TotalDelay.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:45:48.158905+00:00
-- url     : https://prove2.me/submissions/6b65a5d0-d3b6-4a7e-8dcb-423dcb602b2a

import Mathlib
import Definitions.hex_c4.hex_b0.Def_RunwayCPS_TotalDelay_Network

open RunwayCPS.TotalDelay

namespace P4RWP

variable {n : ℕ}

theorem last_eq (w : List (Fin n)) (d : Fin n) (h : 0 < w.length) :
    w[w.length - 1]? = some (w.getLastD d) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem shift (k S : ℕ) (v : ℕ → List (Fin n))
    (hnode : ∀ q ≤ S, IsStageNode k q (v q)) (harc : ∀ q < S, IsArc k q (v q) (v (q + 1)))
    (s : ℕ) (d : Fin n) :
    ∀ t, s + t ≤ S → t < min (2 * k + 1) (s + t + 1) →
      (v (s + t))[(v (s + t)).length - 1 - t]? = some ((v s).getLastD d) := by
  intro t
  induction t with
  | zero =>
    intro h1 h2
    have hlen := (hnode s (by omega)).1
    simpa using last_eq (v s) d (by rw [hlen]; omega)
  | succ t ih =>
    intro h1 h2
    have hlen := (hnode (s + t) (by omega)).1
    have hlen' := (hnode (s + t + 1) (by omega)).1
    have harc' := harc (s + t) (by omega)
    unfold IsArc at harc'
    have ih' := ih (by omega) (by omega)
    have e1 : s + (t + 1) = s + t + 1 := by omega
    rw [e1]
    have hidx : (v (s + t + 1)).length - 1 - (t + 1) < min (2 * k) (s + t + 1) := by
      rw [hlen']; omega
    have := congrArg (fun l => l[(v (s + t + 1)).length - 1 - (t + 1)]?) harc'
    simp only [List.getElem?_take, hidx, if_true, List.getElem?_drop] at this
    rw [this]
    rw [← ih']
    congr 1
    rw [hlen, hlen']
    omega

theorem node_last (k q : ℕ) (w : List (Fin n)) (hw : IsStageNode k q w) (d : Fin n) :
    |(((w.getLastD d : Fin n) : ℕ) : ℤ) - (q : ℤ)| ≤ (k : ℤ) := by
  obtain ⟨hlen, _, hent⟩ := hw
  have hpos : 0 < w.length := by rw [hlen]; omega
  have := hent ⟨w.length - 1, by omega⟩
  have hl := last_eq w d hpos
  rw [List.getElem?_eq_getElem (by omega)] at hl
  simp only [Option.some.injEq] at hl
  simp only [List.get_eq_getElem, hl] at this
  have e : (q : ℤ) + 1 - (w.length : ℤ) + ((w.length - 1 : ℕ) : ℤ) = (q : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ w.length)]
    ring
  rw [e] at this
  exact this

theorem path_bij (k : ℕ) (v : ℕ → List (Fin n)) (hv : IsPath k v) :
    Function.Bijective (pathSeq v) := by
  have hb : ∀ q : Fin n, |(((pathSeq v q : Fin n) : ℕ) : ℤ) - ((q : ℕ) : ℤ)| ≤ (k : ℤ) :=
    fun q => node_last k q (v q) (hv q q.2).1 q
  have aux : ∀ q1 q2 : Fin n, (q1 : ℕ) < q2 → pathSeq v q1 = pathSeq v q2 → False := by
    intro q1 q2 hlt heq
    have b1 := abs_le.1 (hb q1)
    have b2 := abs_le.1 (hb q2)
    rw [heq] at b1
    have hd : (q2 : ℕ) - q1 ≤ 2 * k := by omega
    have hsh := shift k (n - 1) v (fun q hq => (hv q (by omega)).1)
      (fun q hq => (hv q (by omega)).2 (by omega)) q1 q1 ((q2 : ℕ) - q1) (by omega) (by omega)
    have e : (q1 : ℕ) + ((q2 : ℕ) - q1) = (q2 : ℕ) := by omega
    rw [e] at hsh
    have hs := (hv q2 q2.2).1
    have hpos : 0 < (v q2).length := by rw [hs.1]; omega
    have hl := last_eq (v q2) q2 hpos
    have h1 : (v q1).getLastD q1 = (v q2).getLastD q2 := heq
    rw [h1, ← hl] at hsh
    have hidx := (List.getElem?_inj (by omega) hs.2.1).1 hsh
    have hL := hs.1
    rw [hL] at hidx
    omega
  rw [← Finite.injective_iff_bijective]
  intro q1 q2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux q1 q2 hlt heq
  · exact aux q2 q1 hlt heq.symm

theorem getLast_some (w : List (Fin n)) (d : Fin n) (h : 0 < w.length) :
    w.getLast? = some (w.getLastD d) := by
  rw [List.getLastD_eq_getLast?]
  cases hw : w.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hw; subst hw; simp at h
  | some a => rfl

/-- characterisation of the set of earlier final aircraft -/
theorem charac (k s : ℕ) (i : List (Fin n)) (hs : s < n)
    (w : ℕ → List (Fin n)) (hw : IsPath k w) (hws : w s = i)
    (v : ℕ → List (Fin n)) (hv : IsPathTo k s i v) :
    {a : Fin n | ∃ q < s, (v q).getLast? = some a} =
      {a : Fin n | (∃ j, j + 1 < min (2 * k + 1) (s + 1) ∧ i[j]? = some a) ∨
        (a : ℕ) + k < s} := by
  obtain ⟨hvs, hvp⟩ := hv
  have hnode : ∀ q ≤ s, IsStageNode k q (v q) := fun q hq => (hvp q hq).1
  have harc : ∀ q < s, IsArc k q (v q) (v (q + 1)) := fun q hq => (hvp q hq.le).2 hq
  have hL : i.length = min (2 * k + 1) (s + 1) := by rw [← hvs]; exact (hnode s le_rfl).1
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, ha⟩
    have hqlen := (hnode q hq.le).1
    have hpos : 0 < (v q).length := by rw [hqlen]; omega
    rw [getLast_some (v q) a hpos] at ha
    simp only [Option.some.injEq] at ha
    by_cases hc : s - q < min (2 * k + 1) (s + 1)
    · left
      have hsh := shift k s v hnode harc q a (s - q) (by omega) (by omega)
      have e : q + (s - q) = s := by omega
      rw [e, hvs, ha, hL] at hsh
      exact ⟨min (2 * k + 1) (s + 1) - 1 - (s - q), by omega, hsh⟩
    · right
      have b := abs_le.1 (node_last k q (v q) (hnode q hq.le) a)
      rw [ha] at b
      omega
  · rintro (⟨j, hj, ha⟩ | ha)
    · set t := min (2 * k + 1) (s + 1) - 1 - j with ht
      refine ⟨s - t, by omega, ?_⟩
      have hsh := shift k s v hnode harc (s - t) a t (by omega) (by omega)
      have e : s - t + t = s := by omega
      rw [e, hvs, hL] at hsh
      have e2 : min (2 * k + 1) (s + 1) - 1 - t = j := by omega
      rw [e2, ha] at hsh
      have hqlen := (hnode (s - t) (by omega)).1
      rw [getLast_some (v (s - t)) a (by rw [hqlen]; omega)]
      rw [Option.some.injEq] at hsh
      exact congrArg some hsh.symm
    · let v' : ℕ → List (Fin n) := fun q => if q ≤ s then v q else w q
      have hv' : IsPath k v' := by
        intro q hq
        constructor
        · by_cases h : q ≤ s
          · simp only [v', if_pos h]; exact hnode q h
          · simp only [v', if_neg h]; exact (hw q hq).1
        · intro hq1
          by_cases h : q < s
          · simp only [v', if_pos h.le, if_pos (show q + 1 ≤ s by omega)]; exact harc q h
          · by_cases h' : q = s
            · subst h'
              simp only [v', le_refl, if_true, if_neg (show ¬ q + 1 ≤ q by omega), hvs, ← hws]
              exact (hw q hq).2 hq1
            · simp only [v', if_neg (show ¬ q ≤ s by omega),
                if_neg (show ¬ q + 1 ≤ s by omega)]
              exact (hw q hq).2 hq1
      obtain ⟨q, hq⟩ := (path_bij k v' hv').2 a
      have b := abs_le.1 (node_last k q (v' q) (hv' q q.2).1 q)
      have hq' : (v' q).getLastD q = a := hq
      rw [hq'] at b
      have hqs : (q : ℕ) < s := by omega
      refine ⟨q, hqs, ?_⟩
      have hvq : v' q = v q := by simp only [v', if_pos hqs.le]
      rw [hvq] at hq'
      have hqlen := (hnode q hqs.le).1
      rw [getLast_some (v q) q (by rw [hqlen]; omega), hq']

end P4RWP

theorem solution {n : ℕ} (k s : ℕ) (i : List (Fin n)) (hs : s < n)
    (hlive : ∃ w : ℕ → List (Fin n), IsPath k w ∧ w s = i)
    (v v' : ℕ → List (Fin n)) (hv : IsPathTo k s i v) (hv' : IsPathTo k s i v') :
    {a : Fin n | ∃ q < s, (v q).getLast? = some a} =
      {a : Fin n | ∃ q < s, (v' q).getLast? = some a} := by
  obtain ⟨w, hw, hws⟩ := hlive
  rw [P4RWP.charac k s i hs w hw hws v hv, P4RWP.charac k s i hs w hw hws v' hv']
