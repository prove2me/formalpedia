-- Prove2me | solution 1 for OptCorrEqEFG.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:13:57.565906+00:00
-- url     : https://prove2.me/submissions/098a86bd-53b9-4403-8e35-0dd21baa1065

import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

open OptCorrEqEFG OptCorrEqEFG.EFG

variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

private def own (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | NodeKind.player j I, Sum.inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem factor (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i)
    (p : List (V × (ℚ ⊕ ℕ))) :
    (p.map (G.edgeWeight (G.bdeviate τ i α))).prod =
      ((p.filterMap (own G i)).map (fun z => G.bval (G.bdeviate τ i α) i z.1 z.2)).prod *
      (p.map (fun e => if (own G i e).isSome then 1 else G.edgeWeight τ e)).prod := by
  induction p with
  | nil => simp
  | cons e p ih =>
    let f := fun z : ℕ × ℕ => G.bval (G.bdeviate τ i α) i z.1 z.2
    have step : G.edgeWeight (G.bdeviate τ i α) e =
        ((own G i e).map f).getD 1 *
        (if (own G i e).isSome then 1 else G.edgeWeight τ e) := by
      rcases e with ⟨u, l⟩
      cases hk : G.kind u with
      | player j I =>
        cases l with
        | inl q => simp [own, edgeWeight, hk]
        | inr a =>
          by_cases hj : j = i
          · subst j; simp [f, own, hk, edgeWeight]
          · simp [own, hk, hj, edgeWeight, bval, bdeviate]
      | chance => cases l <;> simp [own, hk, edgeWeight]
      | leaf u' => cases l <;> simp [own, hk, edgeWeight]
    simp only [List.map_cons, List.prod_cons, ih, step, List.filterMap_cons]
    cases ho : own G i e with
    | none => simp <;> ring
    | some z => simp [f] <;> ring

theorem solution (G : EFG V) (_ : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n)
    (_ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : ℕ) (α β : G.BStrat i) (_ : G.IsBStrat α)
    (_ : G.IsBStrat β) (v : V) (hv : G.InInfo i I v) :
    G.reach (G.bdeviate τ i α) v * G.reachInfo (G.bdeviate τ i β) i I =
      G.reach (G.bdeviate τ i β) v * G.reachInfo (G.bdeviate τ i α) i I := by
  classical
  simp only [reachInfo, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hh := hPR i I v w hv (Finset.mem_filter.mp hw).2
  change (G.path v).filterMap (own G i) = (G.path w).filterMap (own G i) at hh
  simp only [reach, factor, hh]
  ring
