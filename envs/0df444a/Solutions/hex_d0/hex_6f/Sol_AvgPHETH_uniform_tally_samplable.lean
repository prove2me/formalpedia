-- Prove2me | solution 1 for AvgPHETH.uniform_tally_samplable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:24:38.979463+00:00
-- url     : https://prove2.me/submissions/82e7966e-6023-4af6-821d-4e4da58aa466

import Mathlib
import Definitions.hex_e8.hex_fb.Def_AvgPHETH_IsSampler
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_c1.hex_92.Def_AvgPHETH_tallyDist
open KarpLiptonOM
open AvgPHETH

namespace UTS

/-- trivial machine: starts in the accepting state. -/
def MT : OracleTM where
  Γ := Option Bool
  ι := Function.Embedding.refl _
  Q := Fin 3
  q₀ := 1
  qaccept := 1
  qreject := 2
  qquery := 2
  qyes := 2
  qno := 2
  accept_ne_reject := by decide
  δ := fun q a b => (q, (a, CookPvsNP.Move.right), (b, CookPvsNP.Move.right))

/-- scanning machine: skips the block of ones and the separator. -/
def MU : OracleTM where
  Γ := Option Bool
  ι := Function.Embedding.refl _
  Q := Fin 3
  q₀ := 0
  qaccept := 1
  qreject := 2
  qquery := 2
  qyes := 2
  qno := 2
  accept_ne_reject := by decide
  δ := fun q a b =>
    if a = some (some true) then (0, (a, CookPvsNP.Move.right), (b, CookPvsNP.Move.right))
    else (1, (a, CookPvsNP.Move.right), (b, CookPvsNP.Move.right))

theorem halt_fix (M : OracleTM) (O : Set (List Bool)) (c : M.Cfg) (h : c.state = M.qaccept)
    (j : ℕ) : (M.step O)^[j] c = c := by
  have h1 : M.step O c = c := by
    unfold OracleTM.step
    simp [h]
  exact Function.iterate_fixed h1 j

theorem scan (O : Set (List Bool)) (k : ℕ) (rest : List (Option (Option Bool))) :
    ∀ (L : List (Option (Option Bool))) (qt : Tape (Option Bool)),
    ∃ (L' : List (Option (Option Bool))) (qt' : Tape (Option Bool)),
      (MU.step O)^[k+1] (⟨(0 : Fin 3), ⟨L,
          (List.replicate k (some (some true)) ++ some none :: rest).headD none,
          (List.replicate k (some (some true)) ++ some none :: rest).tail⟩, qt⟩ : MU.Cfg)
        = (⟨(1 : Fin 3), ⟨L', rest.headD none, rest.tail⟩, qt'⟩ : MU.Cfg) := by
  induction k with
  | zero =>
    intro L qt
    refine ⟨some none :: L, qt.move qt.head CookPvsNP.Move.right, ?_⟩
    simp [OracleTM.step, MU, Tape.move]
  | succ k ih =>
    intro L qt
    obtain ⟨L', qt', h⟩ := ih (some (some true) :: L) (qt.move qt.head CookPvsNP.Move.right)
    refine ⟨L', qt', ?_⟩
    rw [Function.iterate_succ_apply, ← h]
    congr 1

theorem bits_map (l : List (Option (Option Bool))) (coins : List Bool) :
    (Tape.bits (Function.Embedding.refl (Option Bool))
      (⟨l, (coins.map (fun b => some (some b))).headD none,
        (coins.map (fun b => some (some b))).tail⟩ : Tape (Option Bool))) = coins := by
  unfold Tape.bits
  cases coins with
  | nil => simp
  | cons a t =>
    simp only [List.map_cons, List.headD_cons, List.tail_cons]
    have : ∀ u : List Bool, ((u.map (fun b => some (some b))).takeWhile
        (fun s => decide (s = some ((Function.Embedding.refl (Option Bool)) (some true)) ∨
          s = some ((Function.Embedding.refl (Option Bool)) (some false))))).map
        (fun s => decide (s = some ((Function.Embedding.refl (Option Bool)) (some true)))) = u := by
      intro u
      induction u with
      | nil => simp
      | cons b u ih =>
        cases b <;> simpa using ih
    exact this (a :: t)

theorem bits_ones (l : List (Option (Option Bool))) (n : ℕ) :
    (Tape.bits (Function.Embedding.refl (Option Bool))
      (⟨l, (List.replicate n (some (some true)) ++ [some none]).headD none,
        (List.replicate n (some (some true)) ++ [some none]).tail⟩ : Tape (Option Bool))) = unary n := by
  have key : ∀ m : ℕ, ((List.replicate m (some (some true)) ++ [some none] :
        List (Option (Option Bool))).takeWhile
        (fun s => decide (s = some ((Function.Embedding.refl (Option Bool)) (some true)) ∨
          s = some ((Function.Embedding.refl (Option Bool)) (some false))))).map
        (fun s => decide (s = some ((Function.Embedding.refl (Option Bool)) (some true))))
        = List.replicate m true := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simpa [List.replicate_succ] using ih
  unfold Tape.bits unary
  cases n with
  | zero => simpa using key 0
  | succ n => simpa [List.replicate_succ] using key (n + 1)

theorem MU_run (O : Set (List Bool)) (n : ℕ) (coins : List Bool) (t : ℕ) (ht : n + 1 ≤ t) :
    (MU.run O t (MU.init (tupleEnc [unary n, coins]))).state = MU.qaccept ∧
    (MU.run O t (MU.init (tupleEnc [unary n, coins]))).work.bits MU.ι = coins := by
  obtain ⟨L', qt', h⟩ := scan O n (coins.map (fun b => some (some b))) [] ⟨[], none, []⟩
  have hinit : MU.init (tupleEnc [unary n, coins]) =
      (⟨(0 : Fin 3), ⟨[],
          (List.replicate n (some (some true)) ++ some none ::
            coins.map (fun b => some (some b))).headD none,
          (List.replicate n (some (some true)) ++ some none ::
            coins.map (fun b => some (some b))).tail⟩, ⟨[], none, []⟩⟩ : MU.Cfg) := by
    simp [OracleTM.init, tupleEnc, unary, MU, List.intercalate]
    exact ⟨rfl, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hrun : MU.run O (n + 1 + j) (MU.init (tupleEnc [unary n, coins])) =
      (⟨(1 : Fin 3), ⟨L', (coins.map (fun b => some (some b))).headD none,
        (coins.map (fun b => some (some b))).tail⟩, qt'⟩ : MU.Cfg) := by
    unfold OracleTM.run
    rw [hinit, Nat.add_comm (n+1) j, Function.iterate_add_apply]
    refine Eq.trans (congrArg _ h) ?_
    exact halt_fix MU O _ rfl j
  rw [hrun]
  exact ⟨rfl, bits_map L' coins⟩

end UTS

open UTS in
theorem solution :
    (∃ (M : OracleTM) (r : Polynomial ℕ) (e : ℕ), ∀ O, IsSampler M r e O uniformDist) ∧
    (∃ (M : OracleTM) (r : Polynomial ℕ) (e : ℕ), ∀ O, IsSampler M r e O tallyDist) := by
  constructor
  · refine ⟨MU, Polynomial.X, 2, fun O n => ?_⟩
    have hb : n + 1 ≤ (n + (Polynomial.X : Polynomial ℕ).eval n) ^ 2 + 2 := by
      simp only [Polynomial.eval_X]; nlinarith
    constructor
    · intro coins
      exact Or.inl (MU_run O n _ _ hb).1
    · have hf : (fun coins : Fin ((Polynomial.X : Polynomial ℕ).eval n) → Bool =>
          outAt MU O ((n + (Polynomial.X : Polynomial ℕ).eval n) ^ 2 + 2)
            (tupleEnc [unary n, List.ofFn coins])) = fun coins => List.ofFn coins := by
        funext coins
        exact (MU_run O n _ _ hb).2
      rw [hf]
      have hn : (Polynomial.X : Polynomial ℕ).eval n = n := Polynomial.eval_X
      have key : ∀ m (hm : m = n), uniformDist n =
          PMF.map (fun coins : Fin m → Bool => List.ofFn coins)
            (PMF.uniformOfFintype (Fin m → Bool)) := by
        rintro m rfl; rfl
      exact key _ hn
  · refine ⟨MT, 0, 0, fun O n => ?_⟩
    have hrun : ∀ t w, MT.run O t (MT.init w) = MT.init w := fun t w =>
      halt_fix MT O _ rfl t
    constructor
    · intro coins
      exact Or.inl (by rw [hrun]; rfl)
    · have hf : (fun coins : Fin ((0 : Polynomial ℕ).eval n) → Bool =>
          outAt MT O ((n + (0 : Polynomial ℕ).eval n) ^ 0 + 0)
            (tupleEnc [unary n, List.ofFn coins])) = fun _ => unary n := by
        funext coins
        unfold outAt
        rw [hrun]
        have hc : List.ofFn coins = [] := by
          apply List.eq_nil_of_length_eq_zero; simp
        rw [hc]
        have hinit : MT.init (tupleEnc [unary n, []]) =
            (⟨(1 : Fin 3), ⟨[],
              (List.replicate n (some (some true)) ++ [some none]).headD none,
              (List.replicate n (some (some true)) ++ [some none]).tail⟩, ⟨[], none, []⟩⟩ : MT.Cfg) := by
          simp [OracleTM.init, tupleEnc, unary, MT, List.intercalate]
          exact ⟨rfl, rfl⟩
        rw [hinit]
        exact bits_ones [] n
      rw [hf]
      unfold tallyDist
      exact (PMF.map_const _ _).symm
