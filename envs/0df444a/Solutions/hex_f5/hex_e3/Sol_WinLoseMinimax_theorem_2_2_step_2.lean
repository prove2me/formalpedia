-- Prove2me | solution 1 for WinLoseMinimax.theorem_2_2_step_2
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T19:36:23.565407+00:00
-- url     : https://prove2.me/submissions/c6058042-2036-439c-b263-821dfc080b84

import Mathlib
import Definitions.hex_77.hex_dd.Def_WinLoseMinimax_Game
import Definitions.hex_64.hex_14.Def_WinLoseMinimax_Families
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

-- vendored from Solutions.Lib.HolzmanGame
section Solutions_Lib_HolzmanGame

/- Ported from google-deepmind/formal-papers-2023, arxiv/2310.19314 (Apache-2.0), an AI-generated
   formalization of Holzman's paper, adapted to our Lean/Mathlib pin. -/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


/-!
# Infinite Two-Person Win-Lose Games: Core Definitions and Basic Properties

This module formalizes the foundational definitions and basic structural properties of infinite
two-person win-lose games from Sections 1 and 2 of Ron Holzman, *"The minimax property in infinite
two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `P2mLib.Holzman.Game`: two-person win-lose game $G = (S, T, \pi)$ with payoff
  $\pi : S \times T \to \{0, 1\}$.
- `P2mLib.Holzman.Game.IsCountable`: countability predicate $|S| = |T| = \aleph_0$.
- `P2mLib.Holzman.Game.dual`: dual game $G^{\mathrm{dual}} = (T, S, 1 - \pi)$
  interchanging the roles of players 1 and 2.
- `P2mLib.Holzman.Game.mixedPayoffENN` /
  `P2mLib.Holzman.Game.mixedPayoff`: expected payoff
  $\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ under countably supported mixed strategies.
- `P2mLib.Holzman.Game.lowerValue`, `P2mLib.Holzman.Game.upperValue`,
  `P2mLib.Holzman.Game.HasMinimaxProperty`: maximin value, minimax value, and the
  minimax property.
- `P2mLib.Holzman.largerNumberGame`: the larger number game (LNG) on
  $\mathbb{N} \times \mathbb{N}$ and proof that it fails the minimax property.
- `P2mLib.Holzman.Game.subgame`, `P2mLib.Holzman.Game.IsTotallyMinimax`,
  `P2mLib.Holzman.Game.Iso`, `P2mLib.Holzman.Game.IsLNGFree`: subgames,
  total minimax property, game isomorphism, and LNG-freeness.
- `P2mLib.Holzman.Game.rowWinSet`, `P2mLib.Holzman.Game.rowWinFamily`,
  `P2mLib.Holzman.Game.rowWinDownFamily`,
  `P2mLib.Holzman.Game.colLoseSet`, `P2mLib.Holzman.Game.colLoseFamily`,
  `P2mLib.Holzman.Game.colLoseDownFamily`,
  `P2mLib.Holzman.IsAscendingUnionClosed`: row-win and column-loss set families,
  downward closures, and ascending-union closure.

## Source correspondence

- `\label{def:11}`: `P2mLib.Holzman.Game`,
  `P2mLib.Holzman.Game.IsCountable`.
- `\label{def:12}`: `P2mLib.Holzman.Game.lowerValue`,
  `P2mLib.Holzman.Game.upperValue`,
  `P2mLib.Holzman.Game.HasMinimaxProperty`.
- `\label{ex:13}`: `P2mLib.Holzman.largerNumberGame`,
  `P2mLib.Holzman.largerNumberGame_lowerValue`,
  `P2mLib.Holzman.largerNumberGame_upperValue`,
  `P2mLib.Holzman.not_largerNumberGame_hasMinimaxProperty`.
- `\label{def:14}`: `P2mLib.Holzman.Game.subgame`,
  `P2mLib.Holzman.Game.IsTotallyMinimax`.
- `\label{def:21}`: `P2mLib.Holzman.IsAscendingUnionClosed`.
- `\label{def:28}`: `P2mLib.Holzman.Game.Iso`,
  `P2mLib.Holzman.Game.IsLNGFree`.

## Formalization Notes

None.
-/


open scoped Cardinal ENNReal

namespace P2mLib.Holzman

/-! ### 1. Win-lose games and countability -/

/-- A two-person win-lose game $G = (S, T, \pi)$ with pure strategy sets $S, T$ and payoff
$\pi : S \times T \to \{0, 1\}$, where $1$ denotes a win for player 1 and $0$ denotes a win
for player 2. -/
@[ext]
structure Game (S T : Type*) where
  /-- The win-lose payoff function $\pi : S \times T \to \{0, 1\}$. -/
  payoff : S → T → Fin 2

section BasicGame

variable {S T : Type*}

/-- A game $G = (S, T, \pi)$ is *countable* if $|S| = |T| = \aleph_0$. -/
def Game.IsCountable (_G : Game S T) : Prop :=
  #S = ℵ₀ ∧ #T = ℵ₀

/-- Definitional unfolding of `Game.IsCountable`. -/
lemma Game.isCountable_def (G : Game S T) : G.IsCountable = (#S = ℵ₀ ∧ #T = ℵ₀) := rfl

/-- Characterization of `Game.IsCountable` via `Countable` and `Infinite`. -/
theorem Game.isCountable_iff_countable_and_infinite (G : Game S T) :
    G.IsCountable ↔ (Countable S ∧ Infinite S) ∧ (Countable T ∧ Infinite T) := by
  rw [Game.isCountable_def, ← Cardinal.denumerable_iff, ← Cardinal.denumerable_iff,
    nonempty_denumerable_iff, nonempty_denumerable_iff]

/-- Characterization of `Game.IsCountable` via bijections with $\mathbb{N}$. -/
theorem Game.isCountable_iff_equiv_nat (G : Game S T) :
    G.IsCountable ↔ Nonempty (S ≃ ℕ) ∧ Nonempty (T ≃ ℕ) := by
  rw [Game.isCountable_def]
  constructor
  · rintro ⟨hS, hT⟩
    obtain ⟨dS⟩ := Cardinal.denumerable_iff.mpr hS
    obtain ⟨dT⟩ := Cardinal.denumerable_iff.mpr hT
    exact ⟨⟨@Denumerable.eqv S dS⟩, ⟨@Denumerable.eqv T dT⟩⟩
  · rintro ⟨⟨eS⟩, ⟨eT⟩⟩
    have : Countable S := Countable.of_equiv ℕ eS.symm
    have : Infinite S := Infinite.of_injective eS.symm eS.symm.injective
    have : Countable T := Countable.of_equiv ℕ eT.symm
    have : Infinite T := Infinite.of_injective eT.symm eT.symm.injective
    exact ⟨Cardinal.mk_eq_aleph0 S, Cardinal.mk_eq_aleph0 T⟩

/-- The dual game $G^{\mathrm{dual}} = (T, S, 1 - \pi)$ obtained by interchanging the roles of
players 1 and 2. -/
def Game.dual (G : Game S T) : Game T S where
  payoff t s := 1 - G.payoff s t

/-- Payoff evaluation in the dual game. -/
@[simp]
theorem Game.dual_payoff (G : Game S T) (t : T) (s : S) :
    G.dual.payoff t s = 1 - G.payoff s t := rfl

/-- Taking the dual game twice recovers the original game. -/
@[simp]
theorem Game.dual_dual (G : Game S T) : G.dual.dual = G := by
  ext s t
  simp only [Game.dual_payoff]
  rcases h : G.payoff s t with ⟨val, hlt⟩
  interval_cases val <;> simp

/-- The subgame $G' = (S', T', \pi')$ obtained by restricting $G$ to subsets $S' \subseteq S$
and $T' \subseteq T$. -/
def Game.subgame (G : Game S T) (S' : Set S) (T' : Set T) : Game S' T' where
  payoff s t := G.payoff s.1 t.1

/-- Payoff evaluation in a subgame. -/
@[simp]
theorem Game.subgame_payoff (G : Game S T) (S' : Set S) (T' : Set T) (s : S') (t : T') :
    (G.subgame S' T').payoff s t = G.payoff s.1 t.1 := rfl

/-- An isomorphism between two win-lose games $G_1 = (S_1, T_1, \pi_1)$ and
$G_2 = (S_2, T_2, \pi_2)$ consists of bijections $S_1 \simeq S_2$ and $T_1 \simeq T_2$
preserving the payoff function. -/
@[ext]
structure Game.Iso {S₁ T₁ S₂ T₂ : Type*} (G₁ : Game S₁ T₁) (G₂ : Game S₂ T₂) where
  /-- Bijection between player 1's pure strategies. -/
  fstEquiv : S₁ ≃ S₂
  /-- Bijection between player 2's pure strategies. -/
  sndEquiv : T₁ ≃ T₂
  /-- Payoff preservation under the strategy bijections. -/
  map_payoff : ∀ s t, G₂.payoff (fstEquiv s) (sndEquiv t) = G₁.payoff s t

/-- Identity game isomorphism. -/
@[simps]
def Game.Iso.refl (G : Game S T) : Game.Iso G G where
  fstEquiv := Equiv.refl S
  sndEquiv := Equiv.refl T
  map_payoff _ _ := rfl

/-- Inverse of a game isomorphism. -/
@[simps]
def Game.Iso.symm {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) : Game.Iso G₂ G₁ where
  fstEquiv := e.fstEquiv.symm
  sndEquiv := e.sndEquiv.symm
  map_payoff s t := by
    simpa using (e.map_payoff (e.fstEquiv.symm s) (e.sndEquiv.symm t)).symm

/-- Composition of game isomorphisms. -/
@[simps]
def Game.Iso.trans {S₁ T₁ S₂ T₂ S₃ T₃ : Type*}
    {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} {G₃ : Game S₃ T₃}
    (e₁ : Game.Iso G₁ G₂) (e₂ : Game.Iso G₂ G₃) : Game.Iso G₁ G₃ where
  fstEquiv := e₁.fstEquiv.trans e₂.fstEquiv
  sndEquiv := e₁.sndEquiv.trans e₂.sndEquiv
  map_payoff s t := by
    simp [e₂.map_payoff, e₁.map_payoff]

end BasicGame

/-! ### 2. Mixed strategies and expected payoff -/

section MixedPayoff

variable {S T : Type*}

private lemma finTwo_cast_le_one (x : Fin 2) : ((x.val : ℝ≥0∞)) ≤ 1 := by
  fin_cases x <;> simp

private lemma finTwo_cast_add_dual (x : Fin 2) :
    ((x.val : ℝ≥0∞)) + (((1 - x).val : ℝ≥0∞)) = 1 := by
  fin_cases x <;> simp

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Extended-nonnegative-real expected winning probability of player 1 under mixed strategies
$\mathbf{p} \in \Delta(S)$ and $\mathbf{q} \in \Delta(T)$. -/
noncomputable def Game.mixedPayoffENN (G : Game S T) (p : PMF S) (q : PMF T) : ℝ≥0∞ :=
  ∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞)

/-- Definitional unfolding of `Game.mixedPayoffENN`. -/
lemma Game.mixedPayoffENN_def (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞) := rfl

/-- Expected payoff $\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) \in [0, 1]$ to player 1 under
mixed strategies $\mathbf{p} \in \Delta(S)$ and $\mathbf{q} \in \Delta(T)$. -/
noncomputable def Game.mixedPayoff (G : Game S T) (p : PMF S) (q : PMF T) : ℝ :=
  (G.mixedPayoffENN p q).toReal

/-- Definitional unfolding of `Game.mixedPayoff`. -/
lemma Game.mixedPayoff_def (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = (G.mixedPayoffENN p q).toReal := rfl

/-- The extended expected payoff is bounded above by $1$. -/
theorem Game.mixedPayoffENN_le_one (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q ≤ 1 := by
  rw [Game.mixedPayoffENN_def]
  calc
    (∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞))
      ≤ ∑' s : S, ∑' t : T, p s * q t * 1 :=
        ENNReal.tsum_le_tsum fun s ↦ ENNReal.tsum_le_tsum fun t ↦ mul_le_mul_right (finTwo_cast_le_one _) _
    _ = ∑' s : S, p s * (∑' t : T, q t) := by
        refine tsum_congr fun s ↦ ?_
        simp only [mul_one, ENNReal.tsum_mul_left]
    _ = 1 := by
        simp

/-- The extended expected payoff is finite. -/
theorem Game.mixedPayoffENN_ne_top (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q ≠ ∞ :=
  ((G.mixedPayoffENN_le_one p q).trans_lt ENNReal.one_lt_top).ne

/-- Expected payoff is nonnegative. -/
theorem Game.mixedPayoff_nonneg (G : Game S T) (p : PMF S) (q : PMF T) :
    0 ≤ G.mixedPayoff p q :=
  ENNReal.toReal_nonneg

/-- Expected payoff is at most $1$. -/
theorem Game.mixedPayoff_le_one (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q ≤ 1 := by
  rw [Game.mixedPayoff_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (G.mixedPayoffENN_le_one p q)

/-- Duality identity for extended expected payoffs:
$\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) +
\pi_{\mathrm{dual}}^{\mathrm{mix}}(\mathbf{q}, \mathbf{p}) = 1$. -/
theorem Game.mixedPayoffENN_add_dual (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q + G.dual.mixedPayoffENN q p = 1 := by
  rw [Game.mixedPayoffENN_def, Game.mixedPayoffENN_def]
  have hcomm :
      (∑' t : T, ∑' s : S, q t * p s * ((G.dual.payoff t s).val : ℝ≥0∞)) =
        ∑' s : S, ∑' t : T, p s * q t * (((1 - G.payoff s t).val : ℝ≥0∞)) := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun s ↦ tsum_congr fun t ↦ ?_
    simp [mul_comm]
  rw [hcomm, ← ENNReal.tsum_add]
  have hinner :
      (∑' s : S,
        ((∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞)) +
          ∑' t : T, p s * q t * (((1 - G.payoff s t).val : ℝ≥0∞)))) =
      ∑' s : S, p s * (∑' t : T, q t) := by
    refine tsum_congr fun s ↦ ?_
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    rw [← mul_add, finTwo_cast_add_dual, mul_one]
  rw [hinner]
  simp

/-- Duality identity for real-valued expected payoffs:
$\pi_{\mathrm{dual}}^{\mathrm{mix}}(\mathbf{q}, \mathbf{p})
= 1 - \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem Game.dual_mixedPayoff (G : Game S T) (p : PMF S) (q : PMF T) :
    G.dual.mixedPayoff q p = 1 - G.mixedPayoff p q := by
  have h := congrArg ENNReal.toReal (G.mixedPayoffENN_add_dual p q)
  rw [ENNReal.toReal_add (G.mixedPayoffENN_ne_top p q) (G.dual.mixedPayoffENN_ne_top q p),
    ENNReal.toReal_one] at h
  rw [Game.mixedPayoff_def, Game.mixedPayoff_def]
  linarith

/-- Extended expected payoff when player 1 plays a pure strategy $s \in S$. -/
@[simp]
theorem Game.mixedPayoffENN_pure_left (G : Game S T) (s : S) (q : PMF T) :
    G.mixedPayoffENN (pure s) q = ∑' t : T, q t * ((G.payoff s t).val : ℝ≥0∞) := by
  rw [Game.mixedPayoffENN_def, tsum_eq_single s]
  · change ∑' t : T, PMF.pure s s * q t * ((G.payoff s t).val : ℝ≥0∞) = _
    simp [PMF.pure_apply]
  · intro s' hs'
    change ∑' t : T, PMF.pure s s' * q t * ((G.payoff s' t).val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, hs']

/-- Extended expected payoff when player 2 plays a pure strategy $t \in T$. -/
@[simp]
theorem Game.mixedPayoffENN_pure_right (G : Game S T) (p : PMF S) (t : T) :
    G.mixedPayoffENN p (pure t) = ∑' s : S, p s * ((G.payoff s t).val : ℝ≥0∞) := by
  rw [Game.mixedPayoffENN_def]
  refine tsum_congr fun s ↦ ?_
  rw [tsum_eq_single t]
  · change p s * PMF.pure t t * ((G.payoff s t).val : ℝ≥0∞) = _
    simp [PMF.pure_apply]
  · intro t' ht'
    change p s * PMF.pure t t' * ((G.payoff s t').val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, ht']

/-- Expected payoff on a pair of pure strategies. -/
@[simp]
theorem Game.mixedPayoff_pure_pure (G : Game S T) (s : S) (t : T) :
    G.mixedPayoff (pure s) (pure t) = ((G.payoff s t).val : ℝ) := by
  rw [Game.mixedPayoff_def, Game.mixedPayoffENN_pure_left, tsum_eq_single t]
  · change (PMF.pure t t * ((G.payoff s t).val : ℝ≥0∞)).toReal = _
    simp [PMF.pure_apply]
  · intro t' ht'
    change PMF.pure t t' * ((G.payoff s t').val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, ht']

/-- Extended expected payoff expands linearly in player 1's mixed strategy. -/
theorem Game.mixedPayoffENN_eq_tsum_left (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' s : S, p s * G.mixedPayoffENN (pure s) q := by
  rw [Game.mixedPayoffENN_def]
  refine tsum_congr fun s ↦ ?_
  rw [Game.mixedPayoffENN_pure_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  ring

/-- Extended expected payoff expands linearly in player 2's mixed strategy. -/
theorem Game.mixedPayoffENN_eq_tsum_right (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' t : T, q t * G.mixedPayoffENN p (pure t) := by
  rw [Game.mixedPayoffENN_def, ENNReal.tsum_comm]
  refine tsum_congr fun t ↦ ?_
  rw [Game.mixedPayoffENN_pure_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  ring

/-- Real-valued expected payoff expands linearly in player 1's mixed strategy. -/
theorem Game.mixedPayoff_eq_tsum_left (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_eq_tsum_left, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun s ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro s
    exact ENNReal.mul_ne_top (p.apply_ne_top s) (G.mixedPayoffENN_ne_top (pure s) q)

/-- Real-valued expected payoff expands linearly in player 2's mixed strategy. -/
theorem Game.mixedPayoff_eq_tsum_right (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_eq_tsum_right, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun t ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro t
    exact ENNReal.mul_ne_top (q.apply_ne_top t) (G.mixedPayoffENN_ne_top p (pure t))

/-- Real-valued expected payoff against a pure strategy $t \in T$. -/
theorem Game.mixedPayoff_pure_right (G : Game S T) (p : PMF S) (t : T) :
    G.mixedPayoff p (pure t) = ∑' s : S, (p s).toReal * ((G.payoff s t).val : ℝ) := by
  rw [G.mixedPayoff_eq_tsum_left p (pure t)]
  refine tsum_congr fun s ↦ ?_
  rw [G.mixedPayoff_pure_pure]

/-- Real-valued expected payoff of a pure strategy $s \in S$. -/
theorem Game.mixedPayoff_pure_left (G : Game S T) (s : S) (q : PMF T) :
    G.mixedPayoff (pure s) q = ∑' t : T, (q t).toReal * ((G.payoff s t).val : ℝ) := by
  rw [G.mixedPayoff_eq_tsum_right (pure s) q]
  refine tsum_congr fun t ↦ ?_
  rw [G.mixedPayoff_pure_pure]

/-- Monadic bind identity for extended expected payoff in player 1's strategy. -/
theorem Game.mixedPayoffENN_bind_left {α : Type*} (G : Game S T) (μ : PMF α) (f : α → PMF S)
    (q : PMF T) :
    G.mixedPayoffENN (μ.bind f) q = ∑' a : α, μ a * G.mixedPayoffENN (f a) q := by
  rw [Game.mixedPayoffENN_eq_tsum_left]
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [G.mixedPayoffENN_eq_tsum_left (f a) q, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  ring

/-- Monadic bind identity for real-valued expected payoff in player 1's strategy. -/
theorem Game.mixedPayoff_bind_left {α : Type*} (G : Game S T) (μ : PMF α) (f : α → PMF S)
    (q : PMF T) :
    G.mixedPayoff (μ.bind f) q = ∑' a : α, (μ a).toReal * G.mixedPayoff (f a) q := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_bind_left, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro a
    exact ENNReal.mul_ne_top (μ.apply_ne_top a) (G.mixedPayoffENN_ne_top (f a) q)

/-- Functorial pushforward identity for expected payoff in player 1's strategy. -/
@[simp]
theorem Game.mixedPayoff_map_left {α : Type*} (G : Game S T) (f : α → S) (μ : PMF α)
    (q : PMF T) :
    G.mixedPayoff (μ.map f) q = ∑' a : α, (μ a).toReal * G.mixedPayoff (pure (f a)) q := by
  change G.mixedPayoff (μ.bind (pure ∘ f)) q = _
  rw [G.mixedPayoff_bind_left]
  rfl

/-- Functorial pushforward identity for expected payoff in player 2's strategy. -/
@[simp]
theorem Game.mixedPayoff_map_right {β : Type*} (G : Game S T) (p : PMF S) (g : β → T)
    (ν : PMF β) :
    G.mixedPayoff p (ν.map g) = ∑' b : β, (ν b).toReal * G.mixedPayoff p (pure (g b)) := by
  have h1 : G.mixedPayoff p (ν.map g) = 1 - G.dual.mixedPayoff (ν.map g) p := by
    rw [G.dual_mixedPayoff]
    ring
  rw [h1, G.dual.mixedPayoff_map_left]
  have hsum : Summable fun b : β ↦ (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p := by
    refine Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (G.dual.mixedPayoff_nonneg _ _))
      (fun b ↦ ?_) (pmf_summable_toReal ν)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.dual.mixedPayoff_le_one _ _)
  have hsum2 : Summable fun b : β ↦ (ν b).toReal * G.mixedPayoff p (pure (g b)) := by
    refine Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun b ↦ ?_) (pmf_summable_toReal ν)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _)
  have htot :
      (∑' b : β, (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p) +
        (∑' b : β, (ν b).toReal * G.mixedPayoff p (pure (g b))) = 1 := by
    rw [← Summable.tsum_add hsum hsum2]
    have hpt :
        ∀ b : β,
          (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p +
            (ν b).toReal * G.mixedPayoff p (pure (g b)) = (ν b).toReal := by
      intro b
      rw [G.dual_mixedPayoff]
      ring
    simp_rw [hpt, pmf_tsum_toReal]
  linarith

/-- Expected payoff in a subgame agrees with expected payoff of the pushed-forward strategies. -/
theorem Game.subgame_mixedPayoff (G : Game S T) (S' : Set S) (T' : Set T)
    (p : PMF S') (q : PMF T') :
    (G.subgame S' T').mixedPayoff p q = G.mixedPayoff (p.map Subtype.val) (q.map Subtype.val) := by
  rw [(G.subgame S' T').mixedPayoff_eq_tsum_left, G.mixedPayoff_map_left]
  refine tsum_congr fun s ↦ ?_
  congr 1
  rw [(G.subgame S' T').mixedPayoff_eq_tsum_right, G.mixedPayoff_map_right]
  refine tsum_congr fun t ↦ ?_
  simp

/-- Expected payoff is invariant under game isomorphisms. -/
theorem Game.Iso.mixedPayoff_eq {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) (p : PMF S₁) (q : PMF T₁) :
    G₂.mixedPayoff (p.map e.fstEquiv) (q.map e.sndEquiv) = G₁.mixedPayoff p q := by
  rw [G₂.mixedPayoff_map_left, G₁.mixedPayoff_eq_tsum_left]
  refine tsum_congr fun s ↦ ?_
  congr 1
  rw [G₂.mixedPayoff_map_right, G₁.mixedPayoff_eq_tsum_right]
  refine tsum_congr fun t ↦ ?_
  simp [e.map_payoff]

end MixedPayoff

/-! ### 3. Minimax property, larger number game, and total minimax -/

section MinimaxProperty

variable {S T : Type*}

/-- The maximin (lower) value $\sup_{\mathbf{p} \in \Delta(S)} \inf_{\mathbf{q} \in \Delta(T)}
\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ of a game $G$. -/
noncomputable def Game.lowerValue (G : Game S T) : ℝ :=
  sSup (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q))

/-- Definitional unfolding of `Game.lowerValue`. -/
lemma Game.lowerValue_def (G : Game S T) :
    G.lowerValue =
      sSup (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := rfl

/-- The minimax (upper) value $\inf_{\mathbf{q} \in \Delta(T)} \sup_{\mathbf{p} \in \Delta(S)}
\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ of a game $G$. -/
noncomputable def Game.upperValue (G : Game S T) : ℝ :=
  sInf (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q))

/-- Definitional unfolding of `Game.upperValue`. -/
lemma Game.upperValue_def (G : Game S T) :
    G.upperValue =
      sInf (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := rfl

/-- A game $G = (S, T, \pi)$ satisfies the *minimax property* if its lower and upper values
coincide. -/
def Game.HasMinimaxProperty (G : Game S T) : Prop :=
  G.lowerValue = G.upperValue

/-- Definitional unfolding of `Game.HasMinimaxProperty`. -/
lemma Game.hasMinimaxProperty_def (G : Game S T) :
    G.HasMinimaxProperty = (G.lowerValue = G.upperValue) := rfl

private lemma bddBelow_range_mixedPayoff_right (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

/-- Taking the infimum over mixed strategies of player 2 gives the same value as taking the
infimum over pure strategies of player 2. -/
theorem Game.sInf_mixedPayoff_eq_pure [Nonempty T] (G : Game S T) (p : PMF S) :
    sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) =
      sInf (Set.range fun t : T ↦ G.mixedPayoff p (pure t)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨pure t, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    set m := sInf (Set.range fun t : T ↦ G.mixedPayoff p (pure t))
    have hm_bdd : BddBelow (Set.range fun t : T ↦ G.mixedPayoff p (pure t)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact G.mixedPayoff_nonneg p (pure t)⟩
    have hpt : ∀ t : T, (q t).toReal * m ≤ (q t).toReal * G.mixedPayoff p (pure t) := fun t ↦
      mul_le_mul_of_nonneg_left (csInf_le hm_bdd ⟨t, rfl⟩) ENNReal.toReal_nonneg
    have hsum1 : Summable fun t : T ↦ (q t).toReal * m :=
      (pmf_summable_toReal q).mul_right m
    have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
        (pmf_summable_toReal q)
    rw [G.mixedPayoff_eq_tsum_right p q]
    calc
      m = (∑' t : T, (q t).toReal) * m := by rw [pmf_tsum_toReal, one_mul]
      _ = ∑' t : T, (q t).toReal * m := (Summable.tsum_mul_right m (pmf_summable_toReal q)).symm
      _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) := Summable.tsum_le_tsum hpt hsum1 hsum2

/-- Taking the supremum over mixed strategies of player 1 gives the same value as taking the
supremum over pure strategies of player 1. -/
theorem Game.sSup_mixedPayoff_eq_pure [Nonempty S] (G : Game S T) (q : PMF T) :
    sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) =
      sSup (Set.range fun s : S ↦ G.mixedPayoff (pure s) q) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    set M := sSup (Set.range fun s : S ↦ G.mixedPayoff (pure s) q)
    have hM_bdd : BddAbove (Set.range fun s : S ↦ G.mixedPayoff (pure s) q) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact G.mixedPayoff_le_one (pure s) q⟩
    have hpt : ∀ s : S, (p s).toReal * G.mixedPayoff (pure s) q ≤ (p s).toReal * M := fun s ↦
      mul_le_mul_of_nonneg_left (le_csSup hM_bdd ⟨s, rfl⟩) ENNReal.toReal_nonneg
    have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
      refine Summable.of_nonneg_of_le
        (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
        (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
        (pmf_summable_toReal p)
    have hsum2 : Summable fun s : S ↦ (p s).toReal * M :=
      (pmf_summable_toReal p).mul_right M
    rw [G.mixedPayoff_eq_tsum_left p q]
    calc
      ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
        ≤ ∑' s : S, (p s).toReal * M := Summable.tsum_le_tsum hpt hsum1 hsum2
      _ = (∑' s : S, (p s).toReal) * M := Summable.tsum_mul_right M (pmf_summable_toReal p)
      _ = M := by rw [pmf_tsum_toReal, one_mul]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨pure s, rfl⟩

section NonemptyStrategies

variable [Nonempty S] [Nonempty T]

omit [Nonempty S] in
private lemma bddAbove_range_inf (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨pure (Classical.arbitrary T), rfl⟩).trans
    (G.mixedPayoff_le_one _ _)

omit [Nonempty T] in
private lemma bddBelow_range_sup (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg _ _).trans
    (le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨pure (Classical.arbitrary S), rfl⟩)

/-- Weak minimax inequality: for every game with nonempty strategy sets, the lower value is at
most the upper value. -/
theorem Game.lowerValue_le_upperValue (G : Game S T) :
    G.lowerValue ≤ G.upperValue := by
  rw [Game.lowerValue_def, Game.upperValue_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨q, rfl⟩).trans
    (le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨p, rfl⟩)

/-- Lower value is nonnegative. -/
theorem Game.lowerValue_nonneg (G : Game S T) : 0 ≤ G.lowerValue := by
  rw [Game.lowerValue_def]
  refine le_csSup_of_le (bddAbove_range_inf G) ⟨pure (Classical.arbitrary S), rfl⟩ ?_
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  exact G.mixedPayoff_nonneg _ q

/-- Upper value is at most $1$. -/
theorem Game.upperValue_le_one (G : Game S T) : G.upperValue ≤ 1 := by
  rw [Game.upperValue_def]
  refine csInf_le_of_le (bddBelow_range_sup G) ⟨pure (Classical.arbitrary T), rfl⟩ ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact G.mixedPayoff_le_one p _

/-- Lower value is at most $1$. -/
theorem Game.lowerValue_le_one (G : Game S T) : G.lowerValue ≤ 1 :=
  G.lowerValue_le_upperValue.trans G.upperValue_le_one

/-- Upper value is nonnegative. -/
theorem Game.upperValue_nonneg (G : Game S T) : 0 ≤ G.upperValue :=
  G.lowerValue_nonneg.trans G.lowerValue_le_upperValue

/-- Lower value of the dual game equals $1$ minus the upper value of $G$. -/
theorem Game.dual_lowerValue (G : Game S T) :
    G.dual.lowerValue = 1 - G.upperValue := by
  rw [Game.lowerValue_def, Game.upperValue_def]
  have h1 : ∀ q : PMF T,
      sInf (Set.range fun p : PMF S ↦ G.dual.mixedPayoff q p) =
        1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) := by
    intro q
    refine le_antisymm ?_ ?_
    · rw [le_sub_comm]
      refine csSup_le (Set.range_nonempty (fun p : PMF S ↦ G.mixedPayoff p q)) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hle := csInf_le (bddBelow_range_mixedPayoff_right G.dual q) ⟨p, rfl⟩
      dsimp only at hle
      rw [G.dual_mixedPayoff] at hle
      linarith
    · refine le_csInf (Set.range_nonempty (fun p : PMF S ↦ G.dual.mixedPayoff q p)) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [G.dual_mixedPayoff]
      linarith [le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨p, rfl⟩]
  simp_rw [h1]
  have hne : (Set.range fun q : PMF T ↦
      1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)).Nonempty :=
    Set.range_nonempty _
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    linarith [csInf_le (bddBelow_range_sup G) ⟨q, rfl⟩]
  · rw [sub_le_comm]
    refine le_csInf (Set.range_nonempty (fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q))) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    have hle : 1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) ≤
        sSup (Set.range fun q : PMF T ↦
          1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
      refine le_csSup ?_ ⟨q, rfl⟩
      refine ⟨1, ?_⟩
      rintro _ ⟨q', rfl⟩
      have := le_csSup (bddAbove_range_mixedPayoff_left G q')
        ⟨pure (Classical.arbitrary S), rfl⟩
      have := G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q'
      linarith
    linarith

/-- Upper value of the dual game equals $1$ minus the lower value of $G$. -/
theorem Game.dual_upperValue (G : Game S T) :
    G.dual.upperValue = 1 - G.lowerValue := by
  have h := G.dual.dual_lowerValue
  rw [G.dual_dual] at h
  linarith

/-- A game satisfies the minimax property if and only if its dual game does. -/
theorem Game.hasMinimaxProperty_dual_iff (G : Game S T) :
    G.dual.HasMinimaxProperty ↔ G.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, Game.hasMinimaxProperty_def,
    G.dual_lowerValue, G.dual_upperValue]
  constructor <;> intro h <;> linarith

/-- Game isomorphism preserves lower values. -/
theorem Game.Iso.lowerValue_eq {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.lowerValue = G₁.lowerValue := by
  have hinner : ∀ p : PMF S₁,
      sInf (Set.range fun q₂ : PMF T₂ ↦ G₂.mixedPayoff (p.map e.fstEquiv) q₂) =
        sInf (Set.range fun q₁ : PMF T₁ ↦ G₁.mixedPayoff p q₁) := by
    intro p
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q₁, rfl⟩
      dsimp only
      rw [← e.mixedPayoff_eq p q₁]
      exact csInf_le (bddBelow_range_mixedPayoff_right G₂ _) ⟨q₁.map e.sndEquiv, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q₂, rfl⟩
      dsimp only
      have hq : (q₂.map e.sndEquiv.symm).map e.sndEquiv = q₂ := by
        rw [PMF.map_comp]
        ext t
        simp
      have heq := e.mixedPayoff_eq p (q₂.map e.sndEquiv.symm)
      rw [hq] at heq
      rw [heq]
      exact csInf_le (bddBelow_range_mixedPayoff_right G₁ p) ⟨q₂.map e.sndEquiv.symm, rfl⟩
  rw [Game.lowerValue_def, Game.lowerValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p₂, rfl⟩
    dsimp only
    have hp : (p₂.map e.fstEquiv.symm).map e.fstEquiv = p₂ := by
      rw [PMF.map_comp]
      ext s
      simp
    rw [← hp, hinner]
    exact le_csSup (bddAbove_range_inf G₁) ⟨p₂.map e.fstEquiv.symm, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p₁, rfl⟩
    dsimp only
    rw [← hinner p₁]
    exact le_csSup (bddAbove_range_inf G₂) ⟨p₁.map e.fstEquiv, rfl⟩

/-- Game isomorphism preserves upper values. -/
theorem Game.Iso.upperValue_eq {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.upperValue = G₁.upperValue := by
  have edual : Game.Iso G₁.dual G₂.dual :=
    { fstEquiv := e.sndEquiv
      sndEquiv := e.fstEquiv
      map_payoff := fun t s ↦ by simp [e.map_payoff] }
  have h := edual.lowerValue_eq
  rw [G₁.dual_lowerValue, G₂.dual_lowerValue] at h
  linarith

/-- Game isomorphism preserves the minimax property. -/
theorem Game.Iso.hasMinimaxProperty_iff {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.HasMinimaxProperty ↔ G₁.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, Game.hasMinimaxProperty_def, e.lowerValue_eq, e.upperValue_eq]

end NonemptyStrategies

/-! ### 4. The Larger Number Game (Example 1.3), total minimax, and LNG-freeness -/

/-- The *larger number game (LNG)* on $\mathbb{N} \times \mathbb{N}$: player 1 wins if and only if
$s \ge t$. -/
def largerNumberGame : Game ℕ ℕ where
  payoff s t := if t ≤ s then 1 else 0

/-- Payoff evaluation in the larger number game. -/
@[simp]
theorem largerNumberGame_payoff (s t : ℕ) :
    largerNumberGame.payoff s t = if t ≤ s then 1 else 0 := rfl

/-- The larger number game is countable (both strategy sets have cardinality $\aleph_0$). -/
theorem largerNumberGame_isCountable : largerNumberGame.IsCountable := by
  rw [Game.isCountable_iff_equiv_nat]
  exact ⟨⟨Equiv.refl ℕ⟩, ⟨Equiv.refl ℕ⟩⟩

/-- The lower value of the larger number game is $0$. -/
theorem largerNumberGame_lowerValue : largerNumberGame.lowerValue = 0 := by
  refine le_antisymm ?_ largerNumberGame.lowerValue_nonneg
  rw [Game.lowerValue_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum : HasSum (fun s : ℕ ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal p]
    exact (pmf_summable_toReal p).hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have htail : ∑' s : ℕ, (if N ≤ s then (p s).toReal else 0) < ε := by
    have hsplit :
        (∑ i ∈ Finset.range N, (p i).toReal) +
          (∑' s : ℕ, if N ≤ s then (p s).toReal else 0) = 1 := by
      have htot := pmf_tsum_toReal p
      rw [← htot, ← Summable.sum_add_tsum_nat_add N (pmf_summable_toReal p)]
      congr 1
      have hshift :
          (∑' s : ℕ, if N ≤ s then (p s).toReal else 0) =
            ∑' k : ℕ, if N ≤ k + N then (p (k + N)).toReal else 0 := by
        refine (Summable.sum_add_tsum_nat_add N ?_).symm.trans ?_
        · exact Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> positivity)
            (fun s ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
            (pmf_summable_toReal p)
        · rw [Finset.sum_eq_zero (fun i hi ↦ by simp [Finset.mem_range.mp hi]), zero_add]
      rw [hshift]
      refine tsum_congr fun k ↦ ?_
      simp
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hpay : largerNumberGame.mixedPayoff p (pure N) ≤
      ∑' s : ℕ, (if N ≤ s then (p s).toReal else 0) := by
    rw [largerNumberGame.mixedPayoff_pure_right]
    refine Summable.tsum_le_tsum (fun s ↦ ?_) ?_ ?_
    · simp only [largerNumberGame_payoff]
      split_ifs with hNs <;> simp
    · refine Summable.of_nonneg_of_le
        (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun s ↦ ?_) (pmf_summable_toReal p)
      have hle1 : ((largerNumberGame.payoff s N).val : ℝ) ≤ 1 := by
        simp only [largerNumberGame_payoff]
        split_ifs <;> norm_num
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
    · exact Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> positivity)
        (fun s ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
        (pmf_summable_toReal p)
  exact (csInf_le (bddBelow_range_mixedPayoff_right largerNumberGame p) ⟨pure N, rfl⟩).trans
    (hpay.trans htail.le)

/-- The upper value of the larger number game is $1$. -/
theorem largerNumberGame_upperValue : largerNumberGame.upperValue = 1 := by
  have hdual : Game.Iso largerNumberGame.dual (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) :=
    { fstEquiv := (Equiv.Set.univ ℕ).symm
      sndEquiv :=
        { toFun := fun s ↦ ⟨s + 1, Nat.succ_pos s⟩
          invFun := fun s ↦ s.1 - 1
          left_inv := fun s ↦ Nat.add_sub_cancel s 1
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (Nat.sub_add_cancel hs) }
      map_payoff := fun t s ↦ by
        simp only [Game.subgame_payoff, Equiv.coe_fn_mk, largerNumberGame_payoff, Game.dual_payoff]
        by_cases h1 : s + 1 ≤ t
        · have h2 : ¬ (t ≤ s) := not_le.mpr (Nat.lt_of_succ_le h1)
          simp [h1, h2]
        · have h2 : t ≤ s := Nat.le_of_lt_succ (not_le.mp h1)
          simp [h1, h2] }
  have : Nonempty (Set.univ : Set ℕ) := ⟨⟨0, trivial⟩⟩
  have : Nonempty {s : ℕ | 1 ≤ s} := ⟨⟨1, (le_rfl : 1 ≤ 1)⟩⟩
  have hsub_val : (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).lowerValue = 0 := by
    refine le_antisymm ?_ (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).lowerValue_nonneg
    have hemb : ∀ p : PMF (Set.univ : Set ℕ),
        sInf (Set.range fun q : PMF {s : ℕ | 1 ≤ s} ↦
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).mixedPayoff p q) ≤
          sInf (Set.range fun q : PMF ℕ ↦
            largerNumberGame.mixedPayoff (p.map Subtype.val) q) := by
      intro p
      rw [largerNumberGame.sInf_mixedPayoff_eq_pure (p.map Subtype.val)]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      dsimp only
      by_cases ht : 1 ≤ t
      · have hle := csInf_le (bddBelow_range_mixedPayoff_right
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) p) ⟨pure ⟨t, ht⟩, rfl⟩
        dsimp only at hle
        rw [Game.subgame_mixedPayoff] at hle
        change _ ≤ largerNumberGame.mixedPayoff (p.map Subtype.val)
          ((PMF.pure ⟨t, ht⟩).bind (pure ∘ Subtype.val)) at hle
        rwa [PMF.pure_bind] at hle
      · have ht0 : t = 0 := Nat.eq_zero_of_not_pos ht
        subst ht0
        have h1 : largerNumberGame.mixedPayoff (p.map Subtype.val) (pure 0) = 1 := by
          rw [largerNumberGame.mixedPayoff_pure_right]
          have hpt : ∀ s : ℕ, (p.map Subtype.val s).toReal *
              ((largerNumberGame.payoff s 0).val : ℝ) = (p.map Subtype.val s).toReal := by
            intro s
            simp
          simp_rw [hpt, pmf_tsum_toReal]
        rw [h1]
        exact (csInf_le (bddBelow_range_mixedPayoff_right
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) p)
          ⟨pure ⟨1, (le_rfl : 1 ≤ 1)⟩, rfl⟩).trans
          ((largerNumberGame.subgame _ _).mixedPayoff_le_one _ _)
    rw [Game.lowerValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    refine (hemb p).trans ?_
    rw [← largerNumberGame_lowerValue, Game.lowerValue_def]
    exact le_csSup (bddAbove_range_inf largerNumberGame) ⟨p.map Subtype.val, rfl⟩
  have hdl : largerNumberGame.dual.lowerValue = 0 := by
    rw [← hdual.lowerValue_eq, hsub_val]
  rw [largerNumberGame.dual_lowerValue] at hdl
  linarith

/-- The larger number game violates the minimax property. -/
theorem not_largerNumberGame_hasMinimaxProperty : ¬ largerNumberGame.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, largerNumberGame_lowerValue, largerNumberGame_upperValue]
  norm_num

/-- A game $G = (S, T, \pi)$ is *totally minimax* if every nonempty subgame $G' = (S', T', \pi')$
satisfies the minimax property. -/
def Game.IsTotallyMinimax (G : Game S T) : Prop :=
  ∀ (S' : Set S) (T' : Set T), S'.Nonempty → T'.Nonempty → (G.subgame S' T').HasMinimaxProperty

/-- Definitional unfolding of `Game.IsTotallyMinimax`. -/
lemma Game.isTotallyMinimax_def (G : Game S T) :
    G.IsTotallyMinimax =
      ∀ (S' : Set S) (T' : Set T), S'.Nonempty → T'.Nonempty →
        (G.subgame S' T').HasMinimaxProperty := rfl

/-- Every totally minimax game satisfies the minimax property. -/
theorem Game.IsTotallyMinimax.hasMinimaxProperty [Nonempty S] [Nonempty T] (G : Game S T)
    (h : G.IsTotallyMinimax) : G.HasMinimaxProperty := by
  have huniv : Game.Iso (G.subgame Set.univ Set.univ) G :=
    { fstEquiv := Equiv.Set.univ S
      sndEquiv := Equiv.Set.univ T
      map_payoff := fun _ _ ↦ rfl }
  have : Nonempty (Set.univ : Set S) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  have : Nonempty (Set.univ : Set T) := ⟨⟨Classical.arbitrary T, trivial⟩⟩
  exact huniv.hasMinimaxProperty_iff.mpr (h Set.univ Set.univ Set.univ_nonempty Set.univ_nonempty)

/-- Every subgame of a totally minimax game is totally minimax. -/
theorem Game.IsTotallyMinimax.subgame (G : Game S T) (h : G.IsTotallyMinimax)
    (S' : Set S) (T' : Set T) : (G.subgame S' T').IsTotallyMinimax := by
  intro S'' T'' hS'' hT''
  have hsub : Game.Iso ((G.subgame S' T').subgame S'' T'')
      (G.subgame (Subtype.val '' S'') (Subtype.val '' T'')) :=
    { fstEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun x ↦
            ⟨⟨x.1, by obtain ⟨y, -, hyx⟩ := x.2; rw [← hyx]; exact y.2⟩,
              by
                have heq :
                    (⟨x.1, by obtain ⟨y, -, hyx⟩ := x.2; rw [← hyx]; exact y.2⟩ : S') =
                      Classical.choose x.2 :=
                  Subtype.ext (Classical.choose_spec x.2).2.symm
                rw [heq]
                exact (Classical.choose_spec x.2).1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      sndEquiv :=
        { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.1, by obtain ⟨z, -, hzy⟩ := y.2; rw [← hzy]; exact z.2⟩,
              by
                have heq :
                    (⟨y.1, by obtain ⟨z, -, hzy⟩ := y.2; rw [← hzy]; exact z.2⟩ : T') =
                      Classical.choose y.2 :=
                  Subtype.ext (Classical.choose_spec y.2).2.symm
                rw [heq]
                exact (Classical.choose_spec y.2).1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_payoff := fun _ _ ↦ rfl }
  have : Nonempty S'' := hS''.to_subtype
  have : Nonempty T'' := hT''.to_subtype
  have : Nonempty (Subtype.val '' S'') := (hS''.image Subtype.val).to_subtype
  have : Nonempty (Subtype.val '' T'') := (hT''.image Subtype.val).to_subtype
  exact hsub.hasMinimaxProperty_iff.mp
    (h (Subtype.val '' S'') (Subtype.val '' T'') (hS''.image Subtype.val) (hT''.image Subtype.val))

/-- A game $G = (S, T, \pi)$ is *LNG-free* if no subgame of $G$ is isomorphic to the larger
number game. -/
def Game.IsLNGFree (G : Game S T) : Prop :=
  ∀ (S' : Set S) (T' : Set T), IsEmpty (Game.Iso (G.subgame S' T') largerNumberGame)

/-- Definitional unfolding of `Game.IsLNGFree`. -/
lemma Game.isLNGFree_def (G : Game S T) :
    G.IsLNGFree =
      ∀ (S' : Set S) (T' : Set T), IsEmpty (Game.Iso (G.subgame S' T') largerNumberGame) := rfl

/-- Characterization of LNG-freeness via absence of lower-triangular sequences $(s_i, t_j)$. -/
theorem Game.isLNGFree_iff_not_exists_seq (G : Game S T) :
    G.IsLNGFree ↔
      ¬ ∃ (s : ℕ → S) (t : ℕ → T),
        ∀ i j : ℕ, G.payoff (s i) (t j) = if j ≤ i then 1 else 0 := by
  constructor
  · rintro hLNG ⟨s, t, hst⟩
    have hs_inj : Function.Injective s := by
      intro i₁ i₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hst i₁ i₂
        have h2 := hst i₂ i₂
        rw [heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h1
        exact absurd h1 (by decide)
      · have h1 := hst i₂ i₁
        have h2 := hst i₁ i₁
        rw [← heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h1
        exact absurd h1 (by decide)
    have ht_inj : Function.Injective t := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hst j₁ j₁
        have h2 := hst j₁ j₂
        rw [← heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h2
        exact absurd h2 (by decide)
      · have h1 := hst j₂ j₂
        have h2 := hst j₂ j₁
        rw [heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h2
        exact absurd h2 (by decide)
    let eS : ℕ ≃ Set.range s := Equiv.ofInjective s hs_inj
    let eT : ℕ ≃ Set.range t := Equiv.ofInjective t ht_inj
    exact (hLNG (Set.range s) (Set.range t)).false
      { fstEquiv := eS.symm
        sndEquiv := eT.symm
        map_payoff := fun x y ↦ by
          obtain ⟨i, hi⟩ := x.2
          obtain ⟨j, hj⟩ := y.2
          have hx : x = ⟨s i, ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
          have hy : y = ⟨t j, ⟨j, rfl⟩⟩ := Subtype.ext hj.symm
          subst hx hy
          have hi' : eS.symm ⟨s i, ⟨i, rfl⟩⟩ = i := eS.symm_apply_apply i
          have hj' : eT.symm ⟨t j, ⟨j, rfl⟩⟩ = j := eT.symm_apply_apply j
          rw [hi', hj', largerNumberGame_payoff, Game.subgame_payoff, hst i j] }
  · intro hno S' T'
    refine ⟨fun e ↦ hno ?_⟩
    refine ⟨fun i ↦ (e.fstEquiv.symm i).1, fun j ↦ (e.sndEquiv.symm j).1, fun i j ↦ ?_⟩
    have h := e.map_payoff (e.fstEquiv.symm i) (e.sndEquiv.symm j)
    simpa [largerNumberGame_payoff] using h.symm

/-- Every subgame of an LNG-free game is LNG-free. -/
theorem Game.IsLNGFree.subgame (G : Game S T) (h : G.IsLNGFree) (S' : Set S) (T' : Set T) :
    (G.subgame S' T').IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq] at h ⊢
  rintro ⟨s, t, hst⟩
  exact h ⟨fun i ↦ (s i).1, fun j ↦ (t j).1, hst⟩

/-- LNG-freeness is preserved under game isomorphisms. -/
theorem Game.Iso.isLNGFree_iff {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) : G₂.IsLNGFree ↔ G₁.IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq, Game.isLNGFree_iff_not_exists_seq]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨s, t, hst⟩
    refine ⟨fun i ↦ e.fstEquiv.symm (s i), fun j ↦ e.sndEquiv.symm (t j), fun i j ↦ ?_⟩
    have h := e.map_payoff (e.fstEquiv.symm (s i)) (e.sndEquiv.symm (t j))
    simpa [hst i j] using h.symm
  · rintro ⟨s, t, hst⟩
    exact ⟨fun i ↦ e.fstEquiv (s i), fun j ↦ e.sndEquiv (t j),
      fun i j ↦ (e.map_payoff (s i) (t j)).trans (hst i j)⟩

private lemma not_dual_isLNGFree_of_not {U V : Type*} (H : Game U V)
    (hnot : ¬ H.IsLNGFree) : ¬ H.dual.IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq, not_not] at hnot ⊢
  obtain ⟨s, t, hst⟩ := hnot
  refine ⟨fun i ↦ t (i + 1), fun j ↦ s j, fun i j ↦ ?_⟩
  simp only [Game.dual_payoff, hst j (i + 1)]
  by_cases h1 : j ≤ i
  · have h2 : ¬ (i + 1 ≤ j) := by omega
    simp [h1, h2]
  · have h2 : i + 1 ≤ j := by omega
    simp [h1, h2]

/-- A game is LNG-free if and only if its dual game is LNG-free. -/
theorem Game.isLNGFree_dual_iff (G : Game S T) :
    G.dual.IsLNGFree ↔ G.IsLNGFree := by
  refine ⟨fun hd ↦ by_contra fun h ↦ not_dual_isLNGFree_of_not G h hd,
    fun h ↦ by_contra fun hd ↦ ?_⟩
  have hdd := not_dual_isLNGFree_of_not G.dual hd
  rw [G.dual_dual] at hdd
  exact hdd h

/-- Every totally minimax game is LNG-free. -/
theorem Game.IsTotallyMinimax.isLNGFree (G : Game S T) (h : G.IsTotallyMinimax) :
    G.IsLNGFree := by
  intro S' T'
  refine ⟨fun e ↦ ?_⟩
  have hS' : S'.Nonempty := ⟨e.fstEquiv.symm 0, (e.fstEquiv.symm 0).2⟩
  have hT' : T'.Nonempty := ⟨e.sndEquiv.symm 0, (e.sndEquiv.symm 0).2⟩
  have : Nonempty S' := hS'.to_subtype
  have : Nonempty T' := hT'.to_subtype
  exact not_largerNumberGame_hasMinimaxProperty
    (e.hasMinimaxProperty_iff.mpr (h S' T' hS' hT'))

/-! ### 5. Row-win and column-loss families and ascending-union closure (Section 2) -/

/-- The set $B_s = \{t \in T : \pi(s, t) = 1\}$ of player 2's strategies beaten by $s \in S$. -/
def Game.rowWinSet (G : Game S T) (s : S) : Set T :=
  {t : T | G.payoff s t = 1}

/-- Membership characterization for `Game.rowWinSet`. -/
@[simp, grind =]
theorem Game.mem_rowWinSet_iff (G : Game S T) (s : S) (t : T) :
    t ∈ G.rowWinSet s ↔ G.payoff s t = 1 := Iff.rfl

/-- The family $\mathcal{B}^1(G) = \{B_s : s \in S\}$ of winning sets of player 1's strategies. -/
def Game.rowWinFamily (G : Game S T) : Set (Set T) :=
  Set.range G.rowWinSet

/-- Membership characterization for `Game.rowWinFamily`. -/
@[simp, grind =]
theorem Game.mem_rowWinFamily_iff (G : Game S T) (A : Set T) :
    A ∈ G.rowWinFamily ↔ ∃ s : S, G.rowWinSet s = A := Iff.rfl

/-- The downward closure
$\mathcal{B}^1_{\mathrm{down}}(G) = \{A \subseteq T : \exists s \in S, A \subseteq B_s\}$. -/
def Game.rowWinDownFamily (G : Game S T) : Set (Set T) :=
  {A : Set T | ∃ s : S, A ⊆ G.rowWinSet s}

/-- Membership characterization for `Game.rowWinDownFamily`. -/
@[simp, grind =]
theorem Game.mem_rowWinDownFamily_iff (G : Game S T) (A : Set T) :
    A ∈ G.rowWinDownFamily ↔ ∃ s : S, A ⊆ G.rowWinSet s := Iff.rfl

/-- Every set in $\mathcal{B}^1(G)$ belongs to $\mathcal{B}^1_{\mathrm{down}}(G)$. -/
theorem Game.rowWinFamily_subset_rowWinDownFamily (G : Game S T) :
    G.rowWinFamily ⊆ G.rowWinDownFamily := by
  rintro _ ⟨s, rfl⟩
  exact ⟨s, Set.Subset.rfl⟩

/-- $\mathcal{B}^1_{\mathrm{down}}(G)$ is downward closed. -/
theorem Game.mem_rowWinDownFamily_of_subset (G : Game S T) {A B : Set T}
    (hAB : A ⊆ B) (hB : B ∈ G.rowWinDownFamily) : A ∈ G.rowWinDownFamily := by
  rcases hB with ⟨s, hs⟩
  exact ⟨s, hAB.trans hs⟩

/-- The set $B_t = \{s \in S : \pi(s, t) = 0\}$ of player 1's strategies beaten by $t \in T$. -/
def Game.colLoseSet (G : Game S T) (t : T) : Set S :=
  {s : S | G.payoff s t = 0}

/-- Membership characterization for `Game.colLoseSet`. -/
@[simp, grind =]
theorem Game.mem_colLoseSet_iff (G : Game S T) (t : T) (s : S) :
    s ∈ G.colLoseSet t ↔ G.payoff s t = 0 := Iff.rfl

/-- The family $\mathcal{B}^2(G) = \{B_t : t \in T\}$. -/
def Game.colLoseFamily (G : Game S T) : Set (Set S) :=
  Set.range G.colLoseSet

/-- Membership characterization for `Game.colLoseFamily`. -/
@[simp, grind =]
theorem Game.mem_colLoseFamily_iff (G : Game S T) (A : Set S) :
    A ∈ G.colLoseFamily ↔ ∃ t : T, G.colLoseSet t = A := Iff.rfl

/-- The downward closure
$\mathcal{B}^2_{\mathrm{down}}(G) = \{A \subseteq S : \exists t \in T, A \subseteq B_t\}$. -/
def Game.colLoseDownFamily (G : Game S T) : Set (Set S) :=
  {A : Set S | ∃ t : T, A ⊆ G.colLoseSet t}

/-- Membership characterization for `Game.colLoseDownFamily`. -/
@[simp, grind =]
theorem Game.mem_colLoseDownFamily_iff (G : Game S T) (A : Set S) :
    A ∈ G.colLoseDownFamily ↔ ∃ t : T, A ⊆ G.colLoseSet t := Iff.rfl

/-- The row-win sets of the dual game coincide with the column-loss sets of $G$. -/
@[simp]
theorem Game.dual_rowWinSet (G : Game S T) (t : T) :
    G.dual.rowWinSet t = G.colLoseSet t := by
  ext s
  simp only [Game.mem_rowWinSet_iff, Game.dual_payoff, Game.mem_colLoseSet_iff]
  rcases h : G.payoff s t with ⟨val, hlt⟩
  interval_cases val <;> simp

/-- $\mathcal{B}^1(G^{\mathrm{dual}}) = \mathcal{B}^2(G)$. -/
@[simp]
theorem Game.dual_rowWinFamily (G : Game S T) :
    G.dual.rowWinFamily = G.colLoseFamily := by
  ext A
  simp

/-- $\mathcal{B}^1_{\mathrm{down}}(G^{\mathrm{dual}}) = \mathcal{B}^2_{\mathrm{down}}(G)$. -/
@[simp]
theorem Game.dual_rowWinDownFamily (G : Game S T) :
    G.dual.rowWinDownFamily = G.colLoseDownFamily := by
  ext A
  simp

/-- A family $\mathcal{F}$ of subsets of $X$ is *ascending-union closed* if for every strictly
ascending chain $A_0 \subset A_1 \subset \cdots$ in $\mathcal{F}$, the union $\bigcup_{n} A_n$
also belongs to $\mathcal{F}$. -/
def IsAscendingUnionClosed {X : Type*} (F : Set (Set X)) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, A n ∈ F) → (∀ n, A n ⊂ A (n + 1)) → (⋃ n, A n) ∈ F

/-- Definitional unfolding of `IsAscendingUnionClosed`. -/
lemma isAscendingUnionClosed_def {X : Type*} (F : Set (Set X)) :
    IsAscendingUnionClosed F =
      (∀ A : ℕ → Set X, (∀ n, A n ∈ F) → (∀ n, A n ⊂ A (n + 1)) → (⋃ n, A n) ∈ F) := rfl

end MinimaxProperty

end P2mLib.Holzman

end Solutions_Lib_HolzmanGame

-- vendored from Solutions.Lib.HolzmanCountable
section Solutions_Lib_HolzmanCountable

/- Ported from google-deepmind/formal-papers-2023, arxiv/2310.19314 (Apache-2.0), an AI-generated
   formalization of Holzman's paper, adapted to our Lean/Mathlib pin. The finite minimax theorem
   (PaperLib) and Prokhorov's theorem (TauCeti) are replaced by Mathlib's Sion and Prokhorov. -/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/



/-!
# Sufficient Conditions for the Minimax Property in Countable Win-Lose Games

This module formalizes the main theorems and corollaries of Section 2 of Ron Holzman, *"The minimax
property in infinite two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `P2mLib.Holzman.exists_finset_saddle_right` /
  `P2mLib.Holzman.exists_finset_saddle_left`: von Neumann finite-support saddle
  strategies on finite column or row restrictions of an arbitrary win-lose game.
- `P2mLib.Holzman.exists_prokhorov_mixed_strategy`: Prokhorov weak-compactness and
  `disjointed` measurable selection over closed subsets of $\{0, 1\}^T$ for countable $T$.
- `P2mLib.Holzman.minimax_of_ascendingUnionClosed_rowWinDown` and
  `P2mLib.Holzman.minimax_attainment_of_ascendingUnionClosed_rowWinDown`:
  minimax theorem and attainment of $\max_{\mathbf{p}} \inf_{\mathbf{q}}$ and
  $\max_{\mathbf{p}} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ when
  $\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed.
- `P2mLib.Holzman.minimax_of_ascendingUnionClosed_colLoseDown` and
  `P2mLib.Holzman.minimax_attainment_of_ascendingUnionClosed_colLoseDown`:
  dual minimax theorem and attainment when $\mathcal{B}^2_{\mathrm{down}}(G)$ is
  ascending-union closed.
- `P2mLib.Holzman.ascendingUnionClosed_rowWinDown_tfae`: equivalence of
  ascending-union closure of $\mathcal{B}^1_{\mathrm{down}}(G)$, absence of infinite ascending
  chains in $\mathcal{B}^1_{\mathrm{down}}(G)$, and LNG-freeness when every $B_s$ is finite.
- `P2mLib.Holzman.minimax_eq_zero_of_finite_rowWinSet` and
  `P2mLib.Holzman.minimax_eq_one_of_finite_colLoseSet`: exact values $0$ and $1$
  for countable LNG-free games with finite row-win or column-loss sets.

## Source correspondence

- `\label{thm:22}`:
  `P2mLib.Holzman.minimax_of_ascendingUnionClosed_rowWinDown`,
  `P2mLib.Holzman.minimax_attainment_of_ascendingUnionClosed_rowWinDown`.
- `\label{pro:29}`: `P2mLib.Holzman.ascendingUnionClosed_rowWinDown_tfae`.
- `\label{cor:210}`: `P2mLib.Holzman.minimax_eq_zero_of_finite_rowWinSet`.
- `\label{thm:211}`: `P2mLib.Holzman.minimax_of_ascendingUnionClosed_colLoseDown`,
  `P2mLib.Holzman.minimax_attainment_of_ascendingUnionClosed_colLoseDown`.
- `\label{cor:212}`: `P2mLib.Holzman.minimax_eq_one_of_finite_colLoseSet`.

## Formalization Notes

None.
-/


open scoped Cardinal ENNReal NNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace P2mLib.Holzman

/-! ### 1. Finite-restriction saddle points and Prokhorov weak limits -/

section Helpers

private lemma pmf_summable_toReal_cm {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_cm {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private noncomputable def stdSimplexToPMF {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : w ∈ stdSimplex ℝ α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw.1 a), hw.2, ENNReal.ofReal_one])

private lemma stdSimplexToPMF_toReal {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : w ∈ stdSimplex ℝ α) (a : α) :
    (stdSimplexToPMF w hw a).toReal = w a := by
  simp [stdSimplexToPMF, ENNReal.toReal_ofReal (hw.1 a)]

/-- Bilinear payoff `x^T A y` of a finite matrix game (replaces PaperLib's `matrixBilinearPayoff`). -/
private noncomputable def bilin {M N : Type*} [Fintype M] [Fintype N] (A : M → N → ℝ)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private lemma bilin_single_left {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (A : M → N → ℝ) (i₀ : M) (y : N → ℝ) :
    bilin A (Pi.single i₀ 1) y = ∑ j, A i₀ j * y j := by
  simp [bilin, Pi.single_apply]

private lemma bilin_single_right {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (A : M → N → ℝ) (x : M → ℝ) (j₀ : N) :
    bilin A x (Pi.single j₀ 1) = ∑ i, x i * A i j₀ := by
  simp [bilin, Pi.single_apply]

/-- Von Neumann's minimax theorem for a finite matrix game, from Mathlib's Sion theorem
(replaces PaperLib's `exists_isSaddlePointOn_matrixBilinearPayoff`). -/
private lemma exists_saddle_bilin {M N : Type*} [Fintype M] [Fintype N] [Nonempty M]
    [Nonempty N] (A : M → N → ℝ) :
    ∃ x ∈ stdSimplex ℝ M, ∃ y ∈ stdSimplex ℝ N, ∀ x' ∈ stdSimplex ℝ M, ∀ y' ∈ stdSimplex ℝ N,
      bilin A x y' ≤ bilin A x' y := by
  classical
  let Lx : (N → ℝ) → (M → ℝ) →ₗ[ℝ] ℝ := fun y ↦
    { toFun := fun x ↦ bilin A x y
      map_add' := by intro a b; simp [bilin, add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [bilin, Finset.mul_sum, mul_assoc] }
  let Ly : (M → ℝ) → (N → ℝ) →ₗ[ℝ] ℝ := fun x ↦
    { toFun := fun y ↦ bilin A x y
      map_add' := by intro a b; simp [bilin, mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp only [bilin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hM : (stdSimplex ℝ M).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary M)⟩
  have hN : (stdSimplex ℝ N).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary N)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := bilin A)
    hM (convex_stdSimplex ℝ M) (isCompact_stdSimplex ℝ M)
    (fun y _ ↦ (Lx y).continuous_of_finiteDimensional.continuousOn.lowerSemicontinuousOn)
    (fun y _ ↦ ((Lx y).convexOn (convex_stdSimplex ℝ M)).quasiconvexOn)
    (convex_stdSimplex ℝ N) hN (isCompact_stdSimplex ℝ N)
    (fun x _ ↦ (Ly x).continuous_of_finiteDimensional.continuousOn.upperSemicontinuousOn)
    (fun x _ ↦ ((Ly x).concaveOn (convex_stdSimplex ℝ N)).quasiconcaveOn)
  exact ⟨a, ha, b, hb, fun x hx y hy ↦ hab x hx y hy⟩

/-- Prokhorov on a compact metrizable space via Mathlib (replaces TauCeti's
`finite_measure_subseq_limit`): a sequence of probability measures has a weakly convergent
subsequence. -/
private lemma exists_subseq_weak_limit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ μ₀ : Measure X, ∃ φ : ℕ → ℕ, IsProbabilityMeasure μ₀ ∧ StrictMono φ ∧
      ∀ f : BoundedContinuousFunction X ℝ,
        Tendsto (fun k ↦ ∫ z, f z ∂μ (φ k)) atTop (𝓝 (∫ z, f z ∂μ₀)) := by
  let ν : ℕ → ProbabilityMeasure X := fun n ↦ ⟨μ n, inferInstance⟩
  obtain ⟨ν₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := ν) (fun _ ↦ Set.mem_univ _)
  exact ⟨ν₀, φ, inferInstance, hφ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim⟩

private lemma mixedPayoff_eq_sum_of_finset_right {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) (F : Finset T) (hq : ∀ t ∉ F, q t = 0) :
    G.mixedPayoff p q = ∑ t ∈ F, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [G.mixedPayoff_eq_tsum_right]
  refine tsum_eq_sum (s := F) fun t ht ↦ ?_
  simp [hq t ht]

lemma mixedPayoff_ge_of_forall_pure_right {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ t : T, c ≤ G.mixedPayoff p (pure t)) :
    c ≤ G.mixedPayoff p q := by
  rw [G.mixedPayoff_eq_tsum_right]
  have hsum1 : Summable fun t : T ↦ (q t).toReal * c :=
    (pmf_summable_toReal_cm q).mul_right c
  have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
      (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
      (pmf_summable_toReal_cm q)
  calc c = 1 * c := (one_mul c).symm
    _ = (∑' t : T, (q t).toReal) * c := by rw [pmf_tsum_toReal_cm]
    _ = ∑' t : T, (q t).toReal * c := tsum_mul_right.symm
    _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) :=
        hsum1.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hc t) ENNReal.toReal_nonneg) hsum2

lemma mixedPayoff_le_of_forall_pure_left {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ s : S, G.mixedPayoff (pure s) q ≤ c) :
    G.mixedPayoff p q ≤ c := by
  rw [G.mixedPayoff_eq_tsum_left]
  have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
      (pmf_summable_toReal_cm p)
  have hsum2 : Summable fun s : S ↦ (p s).toReal * c :=
    (pmf_summable_toReal_cm p).mul_right c
  calc ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
      ≤ ∑' s : S, (p s).toReal * c :=
        hsum1.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_left (hc s) ENNReal.toReal_nonneg) hsum2
    _ = (∑' s : S, (p s).toReal) * c := tsum_mul_right
    _ = 1 * c := by rw [pmf_tsum_toReal_cm]
    _ = c := one_mul c

/-- Every win-lose game restricted to a nonempty finite set of columns $F \subseteq T$ admits a
value $v \in [0, 1]$ and mixed strategies $\mathbf{p} \in \Delta(S)$ (finitely supported) and
$\mathbf{q} \in \Delta(T)$ (supported on $F$) witnessing the saddle inequalities. -/
theorem exists_finset_saddle_right {S T : Type*} [Nonempty S] (G : Game S T)
    (F : Finset T) (hF : F.Nonempty) :
    ∃ (v : ℝ) (p : PMF S) (q : PMF T),
      0 ≤ v ∧ v ≤ 1 ∧
      (∃ A : Finset S, ∀ s ∉ A, p s = 0) ∧
      (∀ t ∉ F, q t = 0) ∧
      (∀ t ∈ F, v ≤ G.mixedPayoff p (pure t)) ∧
      (∀ s : S, G.mixedPayoff (pure s) q ≤ v) := by
  classical
  let pat : S → (F → Fin 2) := fun s t ↦ G.payoff s t.1
  let R : Finset (F → Fin 2) := Finset.univ.filter fun u ↦ ∃ s : S, pat s = u
  have hR_ne : R.Nonempty := by
    refine ⟨pat (Classical.arbitrary S), ?_⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Classical.arbitrary S, rfl⟩
  let rep : R → S := fun u ↦ Classical.choose (Finset.mem_filter.mp u.2).2
  have hrep : ∀ u : R, pat (rep u) = u.1 :=
    fun u ↦ Classical.choose_spec (Finset.mem_filter.mp u.2).2
  have hF_type : Nonempty F := hF.to_subtype
  have hR_type : Nonempty R := hR_ne.to_subtype
  let A : F → R → ℝ := fun t u ↦ ((u.1 t).val : ℝ)
  obtain ⟨qF, hqF, pR, hpR, hsaddle⟩ := exists_saddle_bilin A
  let v : ℝ := bilin A qF pR
  let p : PMF S := (stdSimplexToPMF pR hpR).map (fun u : R ↦ rep u)
  let q : PMF T := (stdSimplexToPMF qF hqF).map (fun t : F ↦ t.1)
  have hp_pure : ∀ t : T,
      G.mixedPayoff p (pure t) = ∑ u : R, pR u * ((G.payoff (rep u) t).val : ℝ) := by
    intro t
    rw [G.mixedPayoff_map_left, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [stdSimplexToPMF_toReal, G.mixedPayoff_pure_pure]
  have hq_pure : ∀ s : S,
      G.mixedPayoff (pure s) q = ∑ t : F, qF t * ((G.payoff s t.1).val : ℝ) := by
    intro s
    rw [G.mixedPayoff_map_right, tsum_fintype]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stdSimplexToPMF_toReal, G.mixedPayoff_pure_pure]
  have hv_col : ∀ t ∈ F, v ≤ G.mixedPayoff p (pure t) := by
    intro t ht
    have h1 := hsaddle (Pi.single ⟨t, ht⟩ 1) (single_mem_stdSimplex ℝ _) pR hpR
    rw [bilin_single_left] at h1
    refine h1.trans_eq ?_
    rw [hp_pure t]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpat := congrFun (hrep u) ⟨t, ht⟩
    simp only [pat] at hpat
    simp only [A, hpat, mul_comm]
  have hv_row : ∀ s : S, G.mixedPayoff (pure s) q ≤ v := by
    intro s
    have hsR : pat s ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, rfl⟩
    have h1 :=
      hsaddle qF hqF (Pi.single ⟨pat s, hsR⟩ 1) (single_mem_stdSimplex ℝ _)
    rw [bilin_single_right] at h1
    refine (hq_pure s).le.trans h1
  have hv0 : 0 ≤ v :=
    (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans (hv_row (Classical.arbitrary S))
  have hv1 : v ≤ 1 := by
    obtain ⟨t₀, ht₀⟩ := hF
    exact (hv_col t₀ ht₀).trans (G.mixedPayoff_le_one p (pure t₀))
  refine ⟨v, p, q, hv0, hv1, ⟨Finset.univ.image rep, ?_⟩, ?_, hv_col, hv_row⟩
  · intro s hs
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr]
    intro u
    rw [ite_eq_right_iff]
    intro hsu
    exact False.elim (hs (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hsu.symm⟩))
  · intro t ht
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr]
    intro x
    rw [ite_eq_right_iff]
    intro htx
    exact False.elim (ht (htx ▸ x.2))

/-- Every win-lose game restricted to a nonempty finite set of rows $E \subseteq S$ admits a
value $v \in [0, 1]$ and mixed strategies $\mathbf{p} \in \Delta(S)$ (supported on $E$) and
$\mathbf{q} \in \Delta(T)$ (finitely supported) witnessing the saddle inequalities. -/
theorem exists_finset_saddle_left {S T : Type*} [Nonempty T] (G : Game S T)
    (E : Finset S) (hE : E.Nonempty) :
    ∃ (v : ℝ) (p : PMF S) (q : PMF T),
      0 ≤ v ∧ v ≤ 1 ∧
      (∀ s ∉ E, p s = 0) ∧
      (∃ B : Finset T, ∀ t ∉ B, q t = 0) ∧
      (∀ t : T, v ≤ G.mixedPayoff p (pure t)) ∧
      (∀ s ∈ E, G.mixedPayoff (pure s) q ≤ v) := by
  obtain ⟨v', q, p, hv0, hv1, ⟨B, hB⟩, hpE, hq_col, hq_row⟩ :=
    exists_finset_saddle_right G.dual E hE
  refine ⟨1 - v', p, q, by linarith, by linarith, hpE, ⟨B, hB⟩, ?_, ?_⟩
  · intro t
    have h := hq_row t
    rw [G.dual_mixedPayoff] at h
    linarith
  · intro s hs
    have h := hq_col s hs
    rw [G.dual_mixedPayoff] at h
    linarith

private lemma dist_indicator_le_one {Ω : Type*} (s : Set Ω) (z y : Ω) :
    dist (s.indicator (fun _ : Ω ↦ (1 : ℝ)) z) (s.indicator (fun _ : Ω ↦ (1 : ℝ)) y) ≤ 1 := by
  rw [Real.dist_eq]
  have h1 : 0 ≤ s.indicator (fun _ : Ω ↦ (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have h2 : s.indicator (fun _ : Ω ↦ (1 : ℝ)) z ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [hz]
  have h3 : 0 ≤ s.indicator (fun _ : Ω ↦ (1 : ℝ)) y :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have h4 : s.indicator (fun _ : Ω ↦ (1 : ℝ)) y ≤ 1 := by
    by_cases hy : y ∈ s <;> simp [hy]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prokhorov weak-compactness and measurable-selection step: given a closed nonempty subset
$K \subseteq \{0, 1\}^T$ (with $T$ countable), a sequence of mixed strategies $\mathbf{p}_n \in
\Delta(S)$ whose pure-strategy supports map into $K$, a threshold $v \in \mathbb{R}$ asymptotically
achieved against every $t \in T$, and a countable family $(\mathbf{f}_i)_{i \in \mathbb{N}}$ of
mixed strategies in $\Delta(S)$ covering $K$ up to $\varepsilon \in [0, 1]$, there exists a single
mixed strategy $\mathbf{p} \in \Delta(S)$ achieving at least $v(1 - \varepsilon)$ against every
pure strategy $t \in T$. -/
theorem exists_prokhorov_mixed_strategy {S T : Type*} [Countable T] (G : Game S T)
    {K : Set (T → Fin 2)} (hK_closed : IsClosed K)
    (p : ℕ → PMF S) (hpK : ∀ n : ℕ, ∀ s : S, p n s ≠ 0 → (fun t ↦ G.payoff s t) ∈ K)
    {v : ℝ} (hv : ∀ t : T, ∃ N : ℕ, ∀ n ≥ N, v ≤ G.mixedPayoff (p n) (pure t))
    {ε : ℝ} (hε1 : ε ≤ 1)
    (f : ℕ → PMF S)
    (hcover : ∀ z ∈ K, ∃ i : ℕ, ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)) :
    ∃ p_lim : PMF S, ∀ t : T, v * (1 - ε) ≤ G.mixedPayoff p_lim (pure t) := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  let μ_seq : ℕ → Measure (T → Fin 2) := fun n ↦ ((p n).map rowVec).toMeasure
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (μ_seq n) := fun _ ↦ inferInstance
  obtain ⟨μ₀, φ, hμ₀_fin, hφ, hweak⟩ := exists_subseq_weak_limit μ_seq
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    let oneBCF : BoundedContinuousFunction (T → Fin 2) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun _ ↦ 1, continuous_const⟩ 1 (fun _ _ ↦ by simp)
    have h1 := hweak oneBCF
    have hconst : ∀ k : ℕ, ∫ z, oneBCF z ∂μ_seq (φ k) = 1 := by
      intro k
      simp [oneBCF, measureReal_def]
    simp_rw [hconst] at h1
    have hlim1 : ∫ z, oneBCF z ∂μ₀ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have hreal : μ₀.real Set.univ = 1 := by
      simpa [oneBCF, measureReal_def] using hlim1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ)]
    change ENNReal.ofReal (μ₀.real Set.univ) = 1
    rw [hreal, ENNReal.ofReal_one]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hμ_seq_K : ∀ n : ℕ, μ_seq n Kᶜ = 0 := by
    intro n
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hK_closed.measurableSet.compl,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
      ENNReal.tsum_eq_zero.mpr]
    intro s
    by_cases hps : p n s = 0
    · simp [hps]
    · have hsK : rowVec s ∈ K := hpK n s hps
      simp [Set.indicator, hsK]
  have hμ₀_K : μ₀ Kᶜ = 0 := by
    let cyl : Finset (T × Fin 2) → Set (T → Fin 2) :=
      fun s ↦ {z : T → Fin 2 | ∀ q ∈ s, z q.1 = q.2}
    have hcyl_clopen : ∀ s : Finset (T × Fin 2), IsClopen (cyl s) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have huniv : cyl ∅ = Set.univ := by ext z; simp [cyl]
        rw [huniv]
        exact isClopen_univ
      | insert a s _ ih =>
        have hinter : cyl (insert a s) = ((fun z : T → Fin 2 ↦ z a.1) ⁻¹' {a.2}) ∩ cyl s := by
          ext z
          simp only [cyl, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
            Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hinter]
        exact (IsClopen.preimage (isClopen_discrete {a.2}) (continuous_apply a.1)).inter ih
    have hcyl_null : ∀ s : Finset (T × Fin 2), cyl s ⊆ Kᶜ → μ₀ (cyl s) = 0 := by
      intro s hsK
      let gs : BoundedContinuousFunction (T → Fin 2) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨(cyl s).indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)),
            (hcyl_clopen s).continuous_indicator continuous_const⟩
          1 (dist_indicator_le_one (cyl s))
      have hint_eq : ∀ (μ : Measure (T → Fin 2)), ∫ z, gs z ∂μ = (μ (cyl s)).toReal := by
        intro μ
        change ∫ z, (cyl s).indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)) z ∂μ = _
        rw [integral_indicator_const 1 (hcyl_clopen s).isOpen.measurableSet,
          smul_eq_mul, mul_one, measureReal_def]
      have hseq0 : ∀ k : ℕ, ∫ z, gs z ∂μ_seq (φ k) = 0 := by
        intro k
        rw [hint_eq]
        have hle : μ_seq (φ k) (cyl s) ≤ μ_seq (φ k) Kᶜ := measure_mono hsK
        rw [hμ_seq_K (φ k)] at hle
        rw [nonpos_iff_eq_zero.mp hle]
        simp
      have hlim := hweak gs
      simp_rw [hseq0, hint_eq μ₀] at hlim
      have h0 : (μ₀ (cyl s)).toReal = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
      rcases eq_or_ne (μ₀ (cyl s)) 0 with h | h
      · exact h
      · exfalso
        have hpos : 0 < (μ₀ (cyl s)).toReal := ENNReal.toReal_pos h (measure_ne_top μ₀ (cyl s))
        linarith
    have hKc_union : Kᶜ = ⋃ s : {s : Finset (T × Fin 2) // cyl s ⊆ Kᶜ}, cyl s.1 := by
      ext z
      simp only [Set.mem_iUnion, Subtype.exists]
      refine ⟨fun hz ↦ ?_, fun ⟨s, hsK, hzs⟩ ↦ hsK hzs⟩
      obtain ⟨F, u, hu_nhds, hpi⟩ := isOpen_pi_iff.mp hK_closed.isOpen_compl z hz
      let s : Finset (T × Fin 2) := F.image fun t ↦ (t, z t)
      refine ⟨s, fun y hy ↦ hpi fun t ht ↦ ?_, fun q hq ↦ ?_⟩
      · have hyt : y t = z t := hy (t, z t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
        rw [hyt]
        exact (hu_nhds t ht).2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
        rfl
    rw [hKc_union]
    exact measure_iUnion_null fun s ↦ hcyl_null s.1 s.2
  have hv_meas : ∀ t : T, v ≤ (μ₀ {z : T → Fin 2 | z t = 1}).toReal := by
    intro t
    let St : Set (T → Fin 2) := {z : T → Fin 2 | z t = 1}
    have hSt_clopen : IsClopen St :=
      IsClopen.preimage (isClopen_discrete {1}) (continuous_apply t)
    have hSt_meas : MeasurableSet St := hSt_clopen.isOpen.measurableSet
    let gt : BoundedContinuousFunction (T → Fin 2) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨St.indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)),
          hSt_clopen.continuous_indicator continuous_const⟩
        1 (dist_indicator_le_one St)
    have hint_eq : ∀ (μ : Measure (T → Fin 2)),
        ∫ z, gt z ∂μ = (μ St).toReal := by
      intro μ
      change ∫ z, St.indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)) z ∂μ = _
      rw [integral_indicator_const 1 hSt_meas, smul_eq_mul, mul_one, measureReal_def]
    have hseq_eq : ∀ n : ℕ, ∫ z, gt z ∂μ_seq n = G.mixedPayoff (p n) (pure t) := by
      intro n
      rw [hint_eq (μ_seq n)]
      have hmeas : μ_seq n St = (p n).toOuterMeasure (rowVec ⁻¹' St) := by
        rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hSt_meas, PMF.toOuterMeasure_map_apply]
      rw [hmeas, PMF.toOuterMeasure_apply, G.mixedPayoff_pure_right]
      rw [ENNReal.tsum_toReal_eq (fun s ↦ by
        by_cases hs : s ∈ rowVec ⁻¹' St
        · simp [hs, (p n).apply_ne_top s]
        · simp [hs])]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : G.payoff s t = 1
      · have hs' : s ∈ rowVec ⁻¹' St := hs
        simp [hs', hs]
      · have hs' : s ∉ rowVec ⁻¹' St := hs
        have hval : (G.payoff s t).val = 0 := by
          rcases h : G.payoff s t with ⟨val, hlt⟩
          interval_cases val
          · rfl
          · exact absurd h hs
        simp [hs', hval]
    have hlim_g := hweak gt
    simp_rw [hseq_eq, hint_eq μ₀] at hlim_g
    obtain ⟨N, hN⟩ := hv t
    refine ge_of_tendsto hlim_g (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact hN (φ k) (hk.trans (hφ.id_le k))
  let E : ℕ → Set (T → Fin 2) := fun i ↦
    K ∩ {z : T → Fin 2 | ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)}
  have hE_meas : ∀ i : ℕ, MeasurableSet (E i) := by
    intro i
    refine hK_closed.measurableSet.inter ?_
    have heq :
        {z : T → Fin 2 | ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} =
          ⋂ t : T, {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} := by
      ext z
      simp
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ ?_
    by_cases ht : 1 - ε ≤ G.mixedPayoff (f i) (pure t)
    · have huniv :
          {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} = Set.univ := by
        ext z
        simp [ht]
      rw [huniv]
      exact MeasurableSet.univ
    · have hcompl :
          {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} =
            {z : T → Fin 2 | z t = 1}ᶜ := by
        ext z
        simp [ht]
      rw [hcompl]
      exact ((measurable_pi_apply t) (measurableSet_singleton 1)).compl
  have hE_union : (⋃ i : ℕ, E i) = K := by
    ext z
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hzK, _⟩ ↦ hzK, fun hzK ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcover z hzK
    exact ⟨i, hzK, hi⟩
  let D : ℕ → Set (T → Fin 2) := disjointed E
  have hD_meas : ∀ i : ℕ, MeasurableSet (D i) := MeasurableSet.disjointed hE_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed E
  have hD_union : (⋃ i : ℕ, D i) = K := iUnion_disjointed.trans hE_union
  have hμ₀_K_eq : μ₀ K = 1 :=
    (prob_compl_eq_zero_iff hK_closed.measurableSet).mp hμ₀_K
  have hD_sum : ∑' i : ℕ, μ₀ (D i) = 1 := by
    rw [← measure_iUnion hD_disj hD_meas, hD_union, hμ₀_K_eq]
  let qNat : PMF ℕ := ⟨fun i ↦ μ₀ (D i), ENNReal.summable.hasSum_iff.mpr hD_sum⟩
  let p_lim : PMF S := qNat.bind f
  refine ⟨p_lim, fun t ↦ ?_⟩
  let St : Set (T → Fin 2) := {z : T → Fin 2 | z t = 1}
  have hSt_meas : MeasurableSet St :=
    (measurable_pi_apply t) (measurableSet_singleton 1)
  have hterm : ∀ i : ℕ,
      (μ₀ (D i ∩ St)).toReal * (1 - ε) ≤
        (qNat i).toReal * G.mixedPayoff (f i) (pure t) := by
    intro i
    change (μ₀ (D i ∩ St)).toReal * (1 - ε) ≤ (μ₀ (D i)).toReal * G.mixedPayoff (f i) (pure t)
    by_cases hgood : 1 - ε ≤ G.mixedPayoff (f i) (pure t)
    · have hmono : (μ₀ (D i ∩ St)).toReal ≤ (μ₀ (D i)).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ₀ (D i)) (measure_mono Set.inter_subset_left)
      calc (μ₀ (D i ∩ St)).toReal * (1 - ε)
          ≤ (μ₀ (D i)).toReal * (1 - ε) :=
            mul_le_mul_of_nonneg_right hmono (by linarith)
        _ ≤ (μ₀ (D i)).toReal * G.mixedPayoff (f i) (pure t) :=
            mul_le_mul_of_nonneg_left hgood ENNReal.toReal_nonneg
    · have hemp : D i ∩ St = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hzD, hzSt⟩
        have hzE : z ∈ E i := disjointed_subset E i hzD
        exact hgood (hzE.2 t hzSt)
      simp only [hemp, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (f i) (pure t))
  have hdisj_St : Pairwise (Function.onFun Disjoint fun i : ℕ ↦ D i ∩ St) :=
    hD_disj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left
  have hunion_St : (⋃ i : ℕ, D i ∩ St) = K ∩ St := by
    rw [← Set.iUnion_inter, hD_union]
  have hsum_St : ∑' i : ℕ, (μ₀ (D i ∩ St)).toReal = (μ₀ (K ∩ St)).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ₀ (D i ∩ St)),
      ← measure_iUnion hdisj_St (fun i ↦ (hD_meas i).inter hSt_meas), hunion_St]
  have hK_St : μ₀ (K ∩ St) = μ₀ St := by
    have hunion : (K ∩ St) ∪ (Kᶜ ∩ St) = St := by
      ext z
      by_cases hz : z ∈ K <;> simp [hz]
    have hdisj_c : Disjoint (K ∩ St) (Kᶜ ∩ St) :=
      disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
    have hzero : μ₀ (Kᶜ ∩ St) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans hμ₀_K.le)
    calc μ₀ (K ∩ St) = μ₀ (K ∩ St) + μ₀ (Kᶜ ∩ St) := by rw [hzero, add_zero]
      _ = μ₀ ((K ∩ St) ∪ (Kᶜ ∩ St)) :=
          (measure_union hdisj_c (hK_closed.measurableSet.compl.inter hSt_meas)).symm
      _ = μ₀ St := by rw [hunion]
  have hsum1 : Summable fun i : ℕ ↦ (μ₀ (D i ∩ St)).toReal * (1 - ε) := by
    have h0 : Summable fun i : ℕ ↦ (μ₀ (D i ∩ St)).toReal :=
      ENNReal.summable_toReal (by
        rw [← measure_iUnion hdisj_St (fun i ↦ (hD_meas i).inter hSt_meas)]
        exact measure_ne_top μ₀ _)
    exact h0.mul_right (1 - ε)
  have hsum2 : Summable fun i : ℕ ↦ (qNat i).toReal * G.mixedPayoff (f i) (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (f i) (pure t)))
      (fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (f i) (pure t)))
      (pmf_summable_toReal_cm qNat)
  have hle_St : (μ₀ St).toReal * (1 - ε) ≤ G.mixedPayoff p_lim (pure t) := by
    rw [G.mixedPayoff_bind_left]
    calc (μ₀ St).toReal * (1 - ε)
        = (μ₀ (K ∩ St)).toReal * (1 - ε) := by rw [hK_St]
      _ = (∑' i : ℕ, (μ₀ (D i ∩ St)).toReal) * (1 - ε) := by rw [hsum_St]
      _ = ∑' i : ℕ, (μ₀ (D i ∩ St)).toReal * (1 - ε) := tsum_mul_right.symm
      _ ≤ ∑' i : ℕ, (qNat i).toReal * G.mixedPayoff (f i) (pure t) :=
          hsum1.tsum_le_tsum hterm hsum2
  exact (mul_le_mul_of_nonneg_right (hv_meas t) (by linarith)).trans hle_St

end Helpers

/-! ### 2. Main theorem for countable games (Theorem 2.2) -/

section Theorem22

private lemma isClosed_rowWinDown_set {S T : Type*} [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily} := by
  classical
  refine IsSeqClosed.isClosed fun f z hf hlim ↦ ?_
  have hpt : ∀ t : T, ∀ᶠ n in atTop, f n t = z t := by
    intro t
    have ht := (tendsto_pi_nhds.mp hlim) t
    rwa [nhds_discrete, tendsto_pure] at ht
  let A : Set T := {t : T | z t = 1}
  have hfin_sub : ∀ B : Set T, B.Finite → B ⊆ A → B ∈ G.rowWinDownFamily := by
    intro B hB hBA
    have hev : ∀ᶠ n in atTop, ∀ t ∈ hB.toFinset, f n t = z t :=
      (Finset.eventually_all (hB.toFinset)).mpr fun t _ ↦ hpt t
    obtain ⟨N, hN⟩ := hev.exists
    refine G.mem_rowWinDownFamily_of_subset (fun t htB ↦ ?_) (hf N)
    have htA : z t = 1 := hBA htB
    have hft : f N t = z t := hN t (hB.mem_toFinset.mpr htB)
    simp [hft, htA]
  by_cases hA : A.Finite
  · exact hfin_sub A hA Set.Subset.rfl
  · have hA_inf : A.Infinite := hA
    have hSub_cnt : Countable A := inferInstance
    have hSub_inf : Infinite A := hA_inf.to_subtype
    obtain ⟨dA⟩ := nonempty_denumerable_iff.mpr ⟨hSub_cnt, hSub_inf⟩
    let eA : A ≃ ℕ := @Denumerable.eqv A dA
    let Aseq : ℕ → Set T := fun n ↦ {t : T | ∃ ht : t ∈ A, eA ⟨t, ht⟩ ≤ n}
    have hAseq_sub : ∀ n : ℕ, Aseq n ⊆ A := fun n t ⟨ht, _⟩ ↦ ht
    have hAseq_fin : ∀ n : ℕ, (Aseq n).Finite := by
      intro n
      refine ((Finset.range (n + 1)).finite_toSet.image
        (fun k : ℕ ↦ (eA.symm k).1)).subset ?_
      rintro t ⟨ht, hle⟩
      refine ⟨eA ⟨t, ht⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), ?_⟩
      simp
    have hAseq_mem : ∀ n : ℕ, Aseq n ∈ G.rowWinDownFamily :=
      fun n ↦ hfin_sub (Aseq n) (hAseq_fin n) (hAseq_sub n)
    have hAseq_strict : ∀ n : ℕ, Aseq n ⊂ Aseq (n + 1) := by
      intro n
      refine ⟨fun t ⟨ht, hle⟩ ↦ ⟨ht, hle.trans (Nat.le_succ n)⟩, ?_⟩
      intro hrev
      let x := eA.symm (n + 1)
      have hx1 : x.1 ∈ Aseq (n + 1) := ⟨x.2, by simp [x]⟩
      obtain ⟨hxA, hle⟩ := hrev hx1
      have heq : (⟨x.1, hxA⟩ : A) = x := Subtype.ext rfl
      rw [heq] at hle
      simp only [x, Equiv.apply_symm_apply] at hle
      omega
    have hAseq_union : (⋃ n : ℕ, Aseq n) = A := by
      ext t
      simp only [Set.mem_iUnion, Aseq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ⟨eA ⟨t, ht⟩, ht, le_rfl⟩⟩
    change A ∈ G.rowWinDownFamily
    rw [← hAseq_union]
    exact hclosed Aseq hAseq_mem hAseq_strict

private lemma exists_best_response_pure_left_of_closed {S T : Type*} [Nonempty S] (G : Game S T)
    (hK_closed : IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily})
    (q : PMF T) :
    ∃ s₀ : S, ∀ p : PMF S, G.mixedPayoff p q ≤ G.mixedPayoff (pure s₀) q := by
  let K : Set (T → Fin 2) := {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily}
  have hK_comp : IsCompact K := hK_closed.isCompact
  have hK_ne : K.Nonempty := by
    refine ⟨fun t ↦ G.payoff (Classical.arbitrary S) t, ?_⟩
    change {t : T | G.payoff (Classical.arbitrary S) t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨Classical.arbitrary S, Set.Subset.rfl⟩
  let g : (T → Fin 2) → ℝ := fun z ↦ ∑' t : T, (q t).toReal * ((z t).val : ℝ)
  have hg_cont : Continuous g := by
    refine continuous_tsum
      (fun t ↦ continuous_const.mul
        ((continuous_of_discreteTopology (f := fun x : Fin 2 ↦ (x.val : ℝ))).comp
          (continuous_apply t)))
      (pmf_summable_toReal_cm q)
      (fun t z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))]
    have hval : ((z t).val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (z t).2
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hval
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn
  have hz₀_mem : {t : T | z₀ t = 1} ∈ G.rowWinDownFamily := hz₀K
  rw [G.mem_rowWinDownFamily_iff] at hz₀_mem
  obtain ⟨s₀, hs₀⟩ := hz₀_mem
  have hrow_mem : ∀ s : S, (fun t : T ↦ G.payoff s t) ∈ K := by
    intro s
    change {t : T | G.payoff s t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨s, Set.Subset.rfl⟩
  have hsum_le : ∀ z₁ z₂ : T → Fin 2, (∀ t : T, (z₁ t).val ≤ (z₂ t).val) → g z₁ ≤ g z₂ := by
    intro z₁ z₂ hle
    have hsum1 : Summable fun t : T ↦ (q t).toReal * ((z₁ t).val : ℝ) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by exact_mod_cast Nat.lt_succ_iff.mp (z₁ t).2))
        (pmf_summable_toReal_cm q)
    have hsum2 : Summable fun t : T ↦ (q t).toReal * ((z₂ t).val : ℝ) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by exact_mod_cast Nat.lt_succ_iff.mp (z₂ t).2))
        (pmf_summable_toReal_cm q)
    exact hsum1.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle t)) ENNReal.toReal_nonneg) hsum2
  have hz₀_le_s₀ : g z₀ ≤ G.mixedPayoff (pure s₀) q := by
    rw [G.mixedPayoff_pure_left]
    refine hsum_le z₀ (fun t ↦ G.payoff s₀ t) fun t ↦ ?_
    by_cases hzt : z₀ t = 1
    · have ht_win : G.payoff s₀ t = 1 := hs₀ hzt
      simp [hzt, ht_win]
    · have hval : (z₀ t).val = 0 := by
        rcases h : z₀ t with ⟨val, hlt⟩
        interval_cases val
        · rfl
        · exact absurd h hzt
      simp [hval]
  refine ⟨s₀, fun p ↦ mixedPayoff_le_of_forall_pure_left G p q fun s ↦ ?_⟩
  have hs_le : G.mixedPayoff (pure s) q ≤ g z₀ := by
    rw [G.mixedPayoff_pure_left]
    exact hz₀_max (hrow_mem s)
  exact hs_le.trans hz₀_le_s₀

/-- **Main theorem for countable games (attainment form)**: if $S$ and $T$ are nonempty and
countable and $\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ has a
value $v \in [0, 1]$ achieved by an optimal mixed strategy $\mathbf{p}^* \in \Delta(S)$ and by
pure best responses for player 1 against every $\mathbf{q} \in \Delta(T)$. -/
theorem minimax_attainment_of_ascendingUnionClosed_rowWinDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    ∃ (v : ℝ) (p_opt : PMF S),
      G.lowerValue = v ∧
      G.upperValue = v ∧
      (∀ q : PMF T, v ≤ G.mixedPayoff p_opt q) ∧
      (∀ q : PMF T, ∃ s : S, sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) =
        G.mixedPayoff (pure s) q) := by
  classical
  have hK_closed : IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily} :=
    isClosed_rowWinDown_set G hclosed
  let K : Set (T → Fin 2) := {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily}
  have hK_ne : K.Nonempty := by
    refine ⟨fun t ↦ G.payoff (Classical.arbitrary S) t, ?_⟩
    change {t : T | G.payoff (Classical.arbitrary S) t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨Classical.arbitrary S, Set.Subset.rfl⟩
  obtain ⟨enumT, henumT⟩ := exists_surjective_nat T
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image enumT
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := fun n ↦
    ⟨enumT 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hF_sub : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n ↦
    Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))
  have hstep : ∀ n : ℕ,
      ∃ (vn : ℝ) (pn : PMF S) (qn : PMF T),
        0 ≤ vn ∧ vn ≤ 1 ∧
        (∀ t ∉ F n, qn t = 0) ∧
        (∀ t ∈ F n, vn ≤ G.mixedPayoff pn (pure t)) ∧
        (∀ s : S, G.mixedPayoff (pure s) qn ≤ vn) := by
    intro n
    obtain ⟨vn, pn, qn, hv0, hv1, _, hqF, hcol, hrow⟩ :=
      exists_finset_saddle_right G (F n) (hF_ne n)
    exact ⟨vn, pn, qn, hv0, hv1, hqF, hcol, hrow⟩
  choose vn pn qn hvn0 hvn1 hqnF hpn_col hqn_row using hstep
  have hanti : Antitone vn := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 : vn (n + 1) ≤ G.mixedPayoff (pn (n + 1)) (qn n) := by
      rw [mixedPayoff_eq_sum_of_finset_right G (pn (n + 1)) (qn n) (F n) (hqnF n)]
      calc vn (n + 1)
          = (∑ t ∈ F n, (qn n t).toReal) * vn (n + 1) := by
            have htot_eq : (∑' t : T, (qn n t).toReal) = ∑ t ∈ F n, (qn n t).toReal :=
              tsum_eq_sum fun t ht ↦ by simp [hqnF n t ht]
            have htot : ∑ t ∈ F n, (qn n t).toReal = 1 := by
              rw [← htot_eq, pmf_tsum_toReal_cm]
            rw [htot, one_mul]
        _ = ∑ t ∈ F n, (qn n t).toReal * vn (n + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ F n, (qn n t).toReal * G.mixedPayoff (pn (n + 1)) (pure t) :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (hpn_col (n + 1) t (hF_sub n ht)) ENNReal.toReal_nonneg
    have h2 : G.mixedPayoff (pn (n + 1)) (qn n) ≤ vn n :=
      mixedPayoff_le_of_forall_pure_left G (pn (n + 1)) (qn n) (hqn_row n)
    exact h1.trans h2
  let v : ℝ := ⨅ n : ℕ, vn n
  have hbdd : BddBelow (Set.range vn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hvn0 n⟩
  have hv_le : ∀ n : ℕ, v ≤ vn n := fun n ↦ ciInf_le hbdd n
  have hbdd_sup : ∀ q : PMF T, BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
    fun q ↦ ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩
  have hbdd_inf : BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
      (le_csSup (hbdd_sup q) ⟨pure (Classical.arbitrary S), rfl⟩)
  have hupper_le : G.upperValue ≤ v := by
    refine le_ciInf fun n ↦ ?_
    rw [G.upperValue_def]
    refine (csInf_le hbdd_inf ⟨qn n, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left G p (qn n) (hqn_row n)
  obtain ⟨enumS, henumS⟩ := exists_surjective_nat S
  obtain ⟨p_opt, hp_opt⟩ := exists_prokhorov_mixed_strategy G hK_closed pn
    (fun _ s _ ↦ by
      change {t : T | G.payoff s t = 1} ∈ G.rowWinDownFamily
      rw [G.mem_rowWinDownFamily_iff]
      exact ⟨s, Set.Subset.rfl⟩)
    (fun t ↦ by
      obtain ⟨k, hk⟩ := henumT t
      refine ⟨k, fun n hn ↦ (hv_le n).trans (hpn_col n t ?_)⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hk⟩)
    zero_le_one
    (fun i ↦ pure (enumS i))
    (fun z hzK ↦ by
      have hz_mem : {t : T | z t = 1} ∈ G.rowWinDownFamily := hzK
      rw [G.mem_rowWinDownFamily_iff] at hz_mem
      obtain ⟨s, hs⟩ := hz_mem
      obtain ⟨i, hi⟩ := henumS s
      refine ⟨i, fun t hzt ↦ ?_⟩
      have hpay : G.payoff (enumS i) t = 1 := hi.symm ▸ hs hzt
      simp [hpay])
  have hp_opt_all : ∀ q : PMF T, v ≤ G.mixedPayoff p_opt q := by
    intro q
    refine mixedPayoff_ge_of_forall_pure_right G p_opt q fun t ↦ ?_
    simpa using hp_opt t
  have hbdd_p : ∀ p : PMF S, BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
    fun p ↦ ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩
  have hbdd_low : BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (csInf_le (hbdd_p p) ⟨pure (Classical.arbitrary T), rfl⟩).trans
      (G.mixedPayoff_le_one _ _)
  have hv_le_lower : v ≤ G.lowerValue := by
    rw [G.lowerValue_def]
    refine le_trans ?_ (le_csSup hbdd_low ⟨p_opt, rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact hp_opt_all q
  have hlower_eq : G.lowerValue = v :=
    le_antisymm (G.lowerValue_le_upperValue.trans hupper_le) hv_le_lower
  have hupper_eq : G.upperValue = v :=
    le_antisymm hupper_le (hv_le_lower.trans G.lowerValue_le_upperValue)
  refine ⟨v, p_opt, hlower_eq, hupper_eq, hp_opt_all, fun q ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := exists_best_response_pure_left_of_closed G hK_closed q
  refine ⟨s₀, le_antisymm ?_ ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact hs₀ p
  · exact le_csSup (hbdd_sup q) ⟨pure s₀, rfl⟩

/-- **Main theorem for countable games**: if $S$ and $T$ are nonempty and countable and
$\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ satisfies the minimax
property. -/
theorem minimax_of_ascendingUnionClosed_rowWinDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    G.HasMinimaxProperty := by
  obtain ⟨v, _, hl, hu, _, _⟩ := minimax_attainment_of_ascendingUnionClosed_rowWinDown G hclosed
  rw [Game.hasMinimaxProperty_def, hl, hu]

/-! ### 3. Dual theorem for countable games (Theorem 2.11) -/

/-- **Dual theorem for countable games (attainment form)**: if $S$ and $T$ are nonempty and
countable and $\mathcal{B}^2_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ has a
value $v \in [0, 1]$ achieved by an optimal mixed strategy $\mathbf{q}^* \in \Delta(T)$ and by
pure best responses for player 2 against every $\mathbf{p} \in \Delta(S)$. -/
theorem minimax_attainment_of_ascendingUnionClosed_colLoseDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.colLoseDownFamily) :
    ∃ (v : ℝ) (q_opt : PMF T),
      G.lowerValue = v ∧
      G.upperValue = v ∧
      (∀ p : PMF S, G.mixedPayoff p q_opt ≤ v) ∧
      (∀ p : PMF S, ∃ t : T, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) =
        G.mixedPayoff p (pure t)) := by
  have hclosed_dual : IsAscendingUnionClosed G.dual.rowWinDownFamily := by
    rwa [G.dual_rowWinDownFamily]
  obtain ⟨v', q_opt, hl', hu', hq_opt, hbr⟩ :=
    minimax_attainment_of_ascendingUnionClosed_rowWinDown G.dual hclosed_dual
  have hl : G.lowerValue = 1 - v' := by
    have h := G.dual_upperValue
    rw [hu'] at h
    linarith
  have hu : G.upperValue = 1 - v' := by
    have h := G.dual_lowerValue
    rw [hl'] at h
    linarith
  refine ⟨1 - v', q_opt, hl, hu, ?_, ?_⟩
  · intro p
    have h := hq_opt p
    rw [G.dual_mixedPayoff] at h
    linarith
  · intro p
    obtain ⟨t, ht⟩ := hbr p
    refine ⟨t, le_antisymm ?_ ?_⟩
    · exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩ ⟨pure t, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      dsimp only
      have hle :
          G.dual.mixedPayoff q p ≤ sSup (Set.range fun q' : PMF T ↦ G.dual.mixedPayoff q' p) :=
        le_csSup ⟨1, by rintro _ ⟨q', rfl⟩; exact G.dual.mixedPayoff_le_one q' p⟩ ⟨q, rfl⟩
      rw [ht, G.dual_mixedPayoff, G.dual_mixedPayoff] at hle
      linarith

/-- **Dual theorem for countable games**: if $S$ and $T$ are nonempty and countable and
$\mathcal{B}^2_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ satisfies the minimax
property. -/
theorem minimax_of_ascendingUnionClosed_colLoseDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.colLoseDownFamily) :
    G.HasMinimaxProperty := by
  have hclosed_dual : IsAscendingUnionClosed G.dual.rowWinDownFamily := by
    rwa [G.dual_rowWinDownFamily]
  exact G.hasMinimaxProperty_dual_iff.mp
    (minimax_of_ascendingUnionClosed_rowWinDown G.dual hclosed_dual)

end Theorem22

/-! ### 4. Equivalence with LNG-freeness for finite row-win sets (Prop. 2.9, Cor. 2.10 & 2.12) -/

section Proposition29

private lemma infinite_of_strictMono_chain {T : Type*} (A : ℕ → Set T)
    (hstrict : ∀ n : ℕ, A n ⊂ A (n + 1)) : (⋃ n : ℕ, A n).Infinite := by
  intro hfin
  have hcard : ∀ n : ℕ, n ≤ (A n).ncard := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt := Set.ncard_lt_ncard (hstrict n) (hfin.subset (Set.subset_iUnion A (n + 1)))
      omega
  have hle := Set.ncard_le_ncard (Set.subset_iUnion A (hfin.toFinset.card + 1)) hfin
  have hcard_u : (⋃ n : ℕ, A n).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have := hcard (hfin.toFinset.card + 1)
  omega

/-- When all row-win sets $B_s$ ($s \in S$) are finite, ascending-union closure of
$\mathcal{B}^1_{\mathrm{down}}(G)$, absence of countable strictly ascending chains in
$\mathcal{B}^1_{\mathrm{down}}(G)$, and LNG-freeness of $G$ are equivalent. -/
theorem ascendingUnionClosed_rowWinDown_tfae {S T : Type*} (G : Game S T)
    (hfin : ∀ s : S, (G.rowWinSet s).Finite) :
    List.TFAE [
      IsAscendingUnionClosed G.rowWinDownFamily,
      ¬ ∃ A : ℕ → Set T, (∀ n : ℕ, A n ∈ G.rowWinDownFamily) ∧ (∀ n : ℕ, A n ⊂ A (n + 1)),
      G.IsLNGFree
    ] := by
  classical
  tfae_have 1 → 2 := by
    rintro hclosed ⟨A, hmem, hstrict⟩
    have hunion : (⋃ n : ℕ, A n) ∈ G.rowWinDownFamily := hclosed A hmem hstrict
    rw [G.mem_rowWinDownFamily_iff] at hunion
    obtain ⟨s, hs⟩ := hunion
    exact infinite_of_strictMono_chain A hstrict ((hfin s).subset hs)
  tfae_have 2 → 3 := by
    intro hno
    rw [G.isLNGFree_iff_not_exists_seq]
    rintro ⟨s, t, hst⟩
    refine hno ⟨fun n ↦ {x : T | ∃ k ≤ n, t k = x}, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [G.mem_rowWinDownFamily_iff]
      refine ⟨s n, ?_⟩
      rintro x ⟨k, hk, rfl⟩
      rw [G.mem_rowWinSet_iff, hst n k, ite_eq_left_iff]
      exact fun hnk ↦ False.elim (hnk hk)
    · refine ⟨fun x ⟨k, hk, hkx⟩ ↦ ⟨k, hk.trans (Nat.le_succ n), hkx⟩, fun hrev ↦ ?_⟩
      obtain ⟨k, hk, hkt⟩ := hrev ⟨n + 1, le_rfl, rfl⟩
      have h1 := hst k (n + 1)
      have h2 := hst k k
      rw [← hkt, h2] at h1
      simp only [le_refl, ↓reduceIte, not_le.mpr (Nat.lt_succ_of_le hk)] at h1
      exact absurd h1 (by decide)
  tfae_have 3 → 1 := by
    intro hLNG A hmem hstrict
    by_contra _
    have hinf : (⋃ n : ℕ, A n).Infinite := infinite_of_strictMono_chain A hstrict
    have hmono : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := by
      intro m n hmn
      induction hmn with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact ih.trans (hstrict _).1
    let Step : ℕ → Type _ := fun k ↦
      { p : (Fin (k + 1) → T) × (Fin (k + 1) → S) //
        (∀ i : Fin (k + 1), p.1 i ∈ ⋃ n : ℕ, A n) ∧
        (∀ i j : Fin (k + 1), j ≤ i → G.payoff (p.2 i) (p.1 j) = 1) ∧
        (∀ i j : Fin (k + 1), i < j → G.payoff (p.2 i) (p.1 j) = 0) }
    have h0_ex : ∃ t₀ ∈ A 1, t₀ ∉ A 0 := Set.exists_of_ssubset (hstrict 0)
    let t₀ : T := Classical.choose h0_ex
    have ht₀A1 : t₀ ∈ A 1 := (Classical.choose_spec h0_ex).1
    have hs₀_ex : ∃ s₀ : S, A 1 ⊆ G.rowWinSet s₀ := (G.mem_rowWinDownFamily_iff _).mp (hmem 1)
    let s₀ : S := Classical.choose hs₀_ex
    have hs₀ : A 1 ⊆ G.rowWinSet s₀ := Classical.choose_spec hs₀_ex
    let step0 : Step 0 :=
      ⟨(fun _ ↦ t₀, fun _ ↦ s₀),
        fun _ ↦ Set.mem_iUnion.mpr ⟨1, ht₀A1⟩,
        fun i j _ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hi0 hj0
          exact hs₀ ht₀A1,
        fun i j hij ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hi0 hj0
          exact False.elim (lt_irrefl 0 hij)⟩
    have hsucc : ∀ k : ℕ, ∀ st : Step k,
        { st' : Step (k + 1) // ∀ i : Fin (k + 1),
          st'.1.1 i.castSucc = st.1.1 i ∧ st'.1.2 i.castSucc = st.1.2 i } := by
      intro k ⟨⟨ts, ss⟩, hU, hwin, hlose⟩
      let U : Set T := ⋃ i : Fin (k + 1), G.rowWinSet (ss i)
      have hU_fin : U.Finite := Set.finite_iUnion fun i ↦ hfin (ss i)
      have hdiff_ne : ((⋃ n : ℕ, A n) \ U).Nonempty := (hinf.sdiff hU_fin).nonempty
      let t_new : T := Classical.choose hdiff_ne
      have ht_new_union : t_new ∈ ⋃ n : ℕ, A n := (Classical.choose_spec hdiff_ne).1
      have ht_new_notU : t_new ∉ U := (Classical.choose_spec hdiff_ne).2
      let ts' : Fin (k + 2) → T := Fin.snoc ts t_new
      have hts'_U : ∀ j : Fin (k + 2), ts' j ∈ ⋃ n : ℕ, A n := by
        intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simpa [ts'] using ht_new_union
        · simpa [ts'] using hU j₀
      let idx : Fin (k + 2) → ℕ := fun j ↦ Classical.choose (Set.mem_iUnion.mp (hts'_U j))
      have hidx : ∀ j : Fin (k + 2), ts' j ∈ A (idx j) :=
        fun j ↦ Classical.choose_spec (Set.mem_iUnion.mp (hts'_U j))
      let N : ℕ := Finset.univ.sup idx
      have hts'_AN : ∀ j : Fin (k + 2), ts' j ∈ A N :=
        fun j ↦ hmono (Finset.le_sup (Finset.mem_univ j)) (hidx j)
      have hs_new_ex : ∃ s_new : S, A N ⊆ G.rowWinSet s_new :=
        (G.mem_rowWinDownFamily_iff _).mp (hmem N)
      let s_new : S := Classical.choose hs_new_ex
      have hs_new : A N ⊆ G.rowWinSet s_new := Classical.choose_spec hs_new_ex
      let ss' : Fin (k + 2) → S := Fin.snoc ss s_new
      refine ⟨⟨(ts', ss'), hts'_U, ?_, ?_⟩, fun i ↦ ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · intro _
          simp only [ss', Fin.snoc_last]
          exact hs_new (hts'_AN j)
        · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
          · intro hij
            exfalso
            exact not_lt_of_ge hij (Fin.castSucc_lt_last i₀)
          · simp only [ss', ts', Fin.snoc_castSucc]
            exact hwin i₀ j₀ (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · intro hij
          exfalso
          exact not_lt_of_ge (Fin.le_last j) hij
        · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
          · intro _
            simp only [ss', ts', Fin.snoc_castSucc, Fin.snoc_last]
            have hnotMem : t_new ∉ G.rowWinSet (ss i₀) :=
              fun hm ↦ ht_new_notU (Set.mem_iUnion.mpr ⟨i₀, hm⟩)
            rw [G.mem_rowWinSet_iff] at hnotMem
            rcases h : G.payoff (ss i₀) t_new with ⟨val, hlt⟩
            interval_cases val
            · rfl
            · exact absurd h hnotMem
          · simp only [ss', ts', Fin.snoc_castSucc]
            exact hlose i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simp only [ts', ss', Fin.snoc_castSucc, and_self]
    let seq : ∀ k : ℕ, Step k := Nat.rec step0 (fun k st ↦ (hsucc k st).1)
    have hagree : ∀ (k m : ℕ) (hm : m ≤ k),
        (seq k).1.1 ⟨m, Nat.lt_succ_of_le hm⟩ = (seq m).1.1 (Fin.last m) ∧
        (seq k).1.2 ⟨m, Nat.lt_succ_of_le hm⟩ = (seq m).1.2 (Fin.last m) := by
      intro k
      induction k with
      | zero =>
        intro m hm
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro m hm
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact ⟨rfl, rfl⟩
        · have hm_le : m ≤ k := Nat.lt_succ_iff.mp hlt
          let mFin : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
          have hcast : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (k + 2)) = Fin.castSucc mFin := rfl
          rw [hcast]
          have hstep_eq := (hsucc k (seq k)).2 mFin
          exact ⟨hstep_eq.1.trans (ih m hm_le).1, hstep_eq.2.trans (ih m hm_le).2⟩
    rw [G.isLNGFree_iff_not_exists_seq] at hLNG
    refine hLNG ⟨fun i ↦ (seq i).1.2 (Fin.last i), fun j ↦ (seq j).1.1 (Fin.last j), ?_⟩
    intro i j
    dsimp only
    let k := max i j
    have hi : i ≤ k := le_max_left i j
    have hj : j ≤ k := le_max_right i j
    rw [← (hagree k i hi).2, ← (hagree k j hj).1]
    split_ifs with hji
    · exact (seq k).2.2.1 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ hji
    · exact (seq k).2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ (not_le.mp hji)
  tfae_finish

private lemma sInf_mixedPayoff_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Infinite T] (G : Game S T) (hfin : ∀ s : S, (G.rowWinSet s).Finite) (p : PMF S) :
    sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0 := by
  classical
  have hbdd : BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩
  refine le_antisymm ?_
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum : HasSum (fun s : S ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal_cm p]
    exact (pmf_summable_toReal_cm p).hasSum
  have hev : ∀ᶠ A : Finset S in atTop, ∑ s ∈ A, (p s).toReal ∈ Set.Ioo (1 - ε / 2) 2 :=
    hsum.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨A, hA_mem⟩ := hev.exists
  have hA_gt : 1 - ε / 2 < ∑ s ∈ A, (p s).toReal := hA_mem.1
  let U : Finset T := A.biUnion fun s ↦ (hfin s).toFinset
  have hU_inf : ((U : Set T)ᶜ).Infinite := U.finite_toSet.infinite_compl
  obtain ⟨t₀, ht₀U⟩ := hU_inf.nonempty
  have ht₀_not : ∀ s ∈ A, G.payoff s t₀ ≠ 1 := by
    intro s hs hpay
    apply ht₀U
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨s, hs, (hfin s).mem_toFinset.mpr hpay⟩
  have hsum_compl :
      (∑' s : S, if s ∈ A then 0 else (p s).toReal) = 1 - ∑ s ∈ A, (p s).toReal := by
    have hsplit :
        (∑' s : S, if s ∈ A then (p s).toReal else 0) +
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) = ∑' s : S, (p s).toReal := by
      rw [← Summable.tsum_add]
      · refine tsum_congr fun s ↦ ?_
        split_ifs <;> ring
      · exact (pmf_summable_toReal_cm p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      · exact (pmf_summable_toReal_cm p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
    have hfin_eq : (∑' s : S, if s ∈ A then (p s).toReal else 0) = ∑ s ∈ A, (p s).toReal := by
      rw [tsum_eq_sum (s := A)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      · intro s hs
        rw [ite_eq_right_iff]
        exact fun hys ↦ False.elim (hs hys)
    rw [hfin_eq, pmf_tsum_toReal_cm] at hsplit
    linarith
  have hle_t₀ : G.mixedPayoff p (pure t₀) ≤ 1 - ∑ s ∈ A, (p s).toReal := by
    rw [G.mixedPayoff_pure_right, ← hsum_compl]
    have hpay_le : ∀ s : S, ((G.payoff s t₀).val : ℝ) ≤ 1 := fun s ↦ by
      exact_mod_cast Nat.lt_succ_iff.mp (G.payoff s t₀).2
    refine ((pmf_summable_toReal_cm p).of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hpay_le s))).tsum_le_tsum
      (fun s ↦ ?_)
      ((pmf_summable_toReal_cm p).of_nonneg_of_le
        (fun s ↦ by split_ifs <;> positivity)
        (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]))
    by_cases hs : s ∈ A
    · have h0 : (G.payoff s t₀).val = 0 := by
        rcases h : G.payoff s t₀ with ⟨val, hlt⟩
        interval_cases val
        · rfl
        · exact absurd h (ht₀_not s hs)
      simp [hs, h0]
    · simp only [hs, ↓reduceIte]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hpay_le s)
  exact (csInf_le hbdd ⟨pure t₀, rfl⟩).trans (hle_t₀.trans (by linarith))

/-- Whenever all row-win sets $B_s$ ($s \in S$) are finite and player 2 has infinitely many
pure strategies, the lower value $\underline{v}(G)$ equals $0$. -/
theorem lowerValue_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Nonempty S] [Infinite T] (G : Game S T) (hfin : ∀ s : S, (G.rowWinSet s).Finite) :
    G.lowerValue = 0 := by
  rw [Game.lowerValue_def]
  simp_rw [sInf_mixedPayoff_eq_zero_of_finite_rowWinSet G hfin]
  have hrange : (Set.range fun _ : PMF S ↦ (0 : ℝ)) = {0} := by
    ext x
    simp only [Set.mem_range, exists_const, Set.mem_singleton_iff]
    exact eq_comm
  rw [hrange, csSup_singleton]

/-- Let $G = (S, T, \pi)$ be a win-lose game with $S$ nonempty countable and $T$ countably
infinite such that all row-win sets $B_s$ ($s \in S$) are finite and $G$ is LNG-free. Then $G$
satisfies the minimax property with value $0$, every $\mathbf{p} \in \Delta(S)$ satisfies
$\inf_{\mathbf{q} \in \Delta(T)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) = 0$, and every
$\mathbf{q} \in \Delta(T)$ admits a pure best response $s \in S$ achieving
$\sup_{\mathbf{p} \in \Delta(S)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem minimax_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Nonempty S] [Countable S] [Countable T] [Infinite T] (G : Game S T)
    (hfin : ∀ s : S, (G.rowWinSet s).Finite) (hLNG : G.IsLNGFree) :
    G.lowerValue = 0 ∧ G.upperValue = 0 ∧ G.HasMinimaxProperty ∧
      (∀ p : PMF S, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0) ∧
      (∀ q : PMF T, ∃ s : S,
        sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) = G.mixedPayoff (pure s) q) := by
  have hclosed : IsAscendingUnionClosed G.rowWinDownFamily := by
    have htfae := ascendingUnionClosed_rowWinDown_tfae G hfin
    exact (htfae.out 0 2).mpr hLNG
  obtain ⟨_, _, hl, hu, _, hbest⟩ :=
    minimax_attainment_of_ascendingUnionClosed_rowWinDown G hclosed
  have hinf0 : ∀ p : PMF S, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0 :=
    sInf_mixedPayoff_eq_zero_of_finite_rowWinSet G hfin
  have hl0 : G.lowerValue = 0 := lowerValue_eq_zero_of_finite_rowWinSet G hfin
  have hu0 : G.upperValue = 0 := by
    rw [hu, ← hl, hl0]
  have hmin : G.HasMinimaxProperty := by
    rw [Game.hasMinimaxProperty_def, hl0, hu0]
  exact ⟨hl0, hu0, hmin, hinf0, hbest⟩

/-- Let $G = (S, T, \pi)$ be a win-lose game with $S$ countably infinite and $T$ nonempty
countable such that all column-loss sets $B_t$ ($t \in T$) are finite and $G$ is LNG-free. Then
$G$ satisfies the minimax property with value $1$, every $\mathbf{q} \in \Delta(T)$ satisfies
$\sup_{\mathbf{p} \in \Delta(S)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) = 1$, and every
$\mathbf{p} \in \Delta(S)$ admits a pure best response $t \in T$ achieving
$\inf_{\mathbf{q} \in \Delta(T)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem minimax_eq_one_of_finite_colLoseSet {S T : Type*}
    [Countable S] [Infinite S] [Nonempty T] [Countable T] (G : Game S T)
    (hfin : ∀ t : T, (G.colLoseSet t).Finite) (hLNG : G.IsLNGFree) :
    G.lowerValue = 1 ∧ G.upperValue = 1 ∧ G.HasMinimaxProperty ∧
      (∀ q : PMF T, sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) = 1) ∧
      (∀ p : PMF S, ∃ t : T,
        sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = G.mixedPayoff p (pure t)) := by
  have hfin_dual : ∀ t : T, (G.dual.rowWinSet t).Finite := by
    intro t
    rw [G.dual_rowWinSet]
    exact hfin t
  obtain ⟨hl_d, hu_d, hmin_d, hinf_d, hbest_d⟩ :=
    minimax_eq_zero_of_finite_rowWinSet G.dual hfin_dual (G.isLNGFree_dual_iff.mpr hLNG)
  have hl1 : G.lowerValue = 1 := by
    have h := G.dual_upperValue
    rw [hu_d] at h
    linarith
  have hu1 : G.upperValue = 1 := by
    have h := G.dual_lowerValue
    rw [hl_d] at h
    linarith
  have hmin : G.HasMinimaxProperty := G.hasMinimaxProperty_dual_iff.mp hmin_d
  refine ⟨hl1, hu1, hmin, fun q ↦ ?_, fun p ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      exact G.mixedPayoff_le_one p q
    · have hq0 := hinf_d q
      by_contra hlt
      push Not at hlt
      set m := sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)
      have hle : 1 - m ≤ sInf (Set.range fun p : PMF S ↦ G.dual.mixedPayoff q p) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨p, rfl⟩
        dsimp only
        rw [G.dual_mixedPayoff]
        have hp_le : G.mixedPayoff p q ≤ m :=
          le_csSup ⟨1, by rintro _ ⟨p', rfl⟩; exact G.mixedPayoff_le_one p' q⟩ ⟨p, rfl⟩
        linarith
      rw [hq0] at hle
      linarith
  · obtain ⟨t, ht⟩ := hbest_d p
    refine ⟨t, le_antisymm ?_ ?_⟩
    · exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩ ⟨pure t, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      dsimp only
      have hle :
          G.dual.mixedPayoff q p ≤ sSup (Set.range fun q' : PMF T ↦ G.dual.mixedPayoff q' p) :=
        le_csSup ⟨1, by rintro _ ⟨q', rfl⟩; exact G.dual.mixedPayoff_le_one q' p⟩ ⟨q, rfl⟩
      rw [ht, G.dual_mixedPayoff, G.dual_mixedPayoff] at hle
      linarith

end Proposition29

end P2mLib.Holzman

end Solutions_Lib_HolzmanCountable

-- vendored from Solutions.Lib.HolzmanExamples
section Solutions_Lib_HolzmanExamples

/- Ported from google-deepmind/formal-papers-2023, arxiv/2310.19314 (Apache-2.0), an AI-generated
   formalization of Holzman's paper, adapted to our Lean/Mathlib pin. -/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/



/-!
# Rational Finite-Support Approximation and Counterexamples (Remarks 2.3–2.6)

This module formalizes Remarks 2.3–2.6 of Section 2 of Ron Holzman, *"The minimax property in
infinite two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `P2mLib.Holzman.extendedLNG`,
  `P2mLib.Holzman.not_extendedLNG_ascendingUnionClosed`,
  `P2mLib.Holzman.extendedLNG_hasMinimaxProperty`: the larger number game extended by
  a dominating column $\infty$, showing ascending-union closure of $\mathcal{B}^1_{\mathrm{down}}$
  is not necessary for the minimax property.
- `P2mLib.Holzman.remark24Game`,
  `P2mLib.Holzman.remark24Game_rowWinFamily_ascendingUnionClosed`,
  `P2mLib.Holzman.not_remark24Game_hasMinimaxProperty`: game with $\mathcal{B}^1(G)$
  ascending-union closed that fails the minimax property.
- `P2mLib.Holzman.diagGame`, `P2mLib.Holzman.diagGame_hasMinimaxProperty`,
  `P2mLib.Holzman.not_exists_optimal_right_diagGame`: infinite diagonal matching
  pennies, showing $\inf_{\mathbf{q}}$ need not be attained by a minimum.
- `P2mLib.Holzman.exists_rat_finset_pmf_approx`: rational finite-support
  approximation of arbitrary mixed strategies.

## Source correspondence

- `\label{com:23}`: `P2mLib.Holzman.extendedLNG`,
  `P2mLib.Holzman.not_extendedLNG_ascendingUnionClosed`,
  `P2mLib.Holzman.extendedLNG_hasMinimaxProperty`.
- `\label{com:24}`: `P2mLib.Holzman.remark24Game`,
  `P2mLib.Holzman.remark24Game_rowWinFamily_ascendingUnionClosed`,
  `P2mLib.Holzman.not_remark24Game_hasMinimaxProperty`.
- `\label{com:25}`: `P2mLib.Holzman.diagGame`,
  `P2mLib.Holzman.diagGame_hasMinimaxProperty`,
  `P2mLib.Holzman.not_exists_optimal_right_diagGame`.
- `\label{com:26}`: `P2mLib.Holzman.exists_rat_finset_pmf_approx`.

## Formalization Notes

None.
-/


open scoped Cardinal ENNReal NNReal Topology
open Filter Set

namespace P2mLib.Holzman

private lemma pmf_summable_toReal_ex {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_ex {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Every mixed strategy $\mathbf{p} \in \Delta(S)$ can be approximated within any
$\varepsilon > 0$ (uniformly against all $\mathbf{q} \in \Delta(T)$) by a finitely-supported
mixed strategy $\mathbf{p}' \in \Delta(S)$ assigning rational probabilities. -/
theorem exists_rat_finset_pmf_approx {S T : Type*} (G : Game S T)
    (p : PMF S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p' : PMF S) (A : Finset S) (r : S → ℚ),
      (∀ s ∉ A, p' s = 0) ∧
      (∀ s ∉ A, r s = 0) ∧
      (∀ s : S, 0 ≤ r s) ∧
      (∑ s ∈ A, r s = 1) ∧
      (∀ s : S, p' s = ENNReal.ofReal ((r s : ℝ))) ∧
      (∀ q : PMF T, |G.mixedPayoff p q - G.mixedPayoff p' q| ≤ ε) := by
  classical
  have hsum : HasSum (fun s : S ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal_ex p]
    exact (pmf_summable_toReal_ex p).hasSum
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hev : ∀ᶠ A : Finset S in atTop, ∑ s ∈ A, (p s).toReal ∈ Set.Ioo (1 - δ) 2 :=
    hsum.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨A, hA_mem⟩ := hev.exists
  let M : ℝ := ∑ s ∈ A, (p s).toReal
  have hM_gt : 1 - δ < M := hA_mem.1
  have hM_pos : 0 < M := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hM_le_one : M ≤ 1 := by
    rw [← pmf_tsum_toReal_ex p]
    exact (pmf_summable_toReal_ex p).sum_le_tsum A (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [M, hemp] at hM_pos
  obtain ⟨s₀, hs₀A⟩ := hA_ne
  let w : S → ℝ := fun s ↦ if s ∈ A then (p s).toReal / M else 0
  have hw_nonneg : ∀ s : S, 0 ≤ w s := fun s ↦ by
    simp only [w]
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hM_pos.le
    · exact le_rfl
  have hw_sum : ∑ s ∈ A, w s = 1 := by
    calc ∑ s ∈ A, w s
        = ∑ s ∈ A, (p s).toReal / M := Finset.sum_congr rfl fun s hs ↦ by
            rw [ite_eq_left_iff]
            exact fun hns ↦ False.elim (hns hs)
      _ = (∑ s ∈ A, (p s).toReal) / M := (Finset.sum_div _ _ _).symm
      _ = M / M := rfl
      _ = 1 := div_self hM_pos.ne'
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (8 * (A.card : ℝ) / ε + 1)
  have hN_pos : 0 < N := by
    have : 0 < (N : ℝ) := by
      have : 0 ≤ 8 * (A.card : ℝ) / ε := by positivity
      linarith
    exact Nat.cast_pos.mp this
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let k : S → ℕ := fun s ↦
    if s = s₀ then N - ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ else ⌊(N : ℝ) * w s⌋₊
  have hk_sum_erase : ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ ≤ N := by
    have hreal : (∑ u ∈ A.erase s₀, (⌊(N : ℝ) * w u⌋₊ : ℝ)) ≤ (N : ℝ) := by
      calc ∑ u ∈ A.erase s₀, (⌊(N : ℝ) * w u⌋₊ : ℝ)
          ≤ ∑ u ∈ A.erase s₀, (N : ℝ) * w u :=
            Finset.sum_le_sum fun u _ ↦ Nat.floor_le (mul_nonneg hN_real_pos.le (hw_nonneg u))
        _ ≤ ∑ u ∈ A, (N : ℝ) * w u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s₀ A)
              (fun u _ _ ↦ mul_nonneg hN_real_pos.le (hw_nonneg u))
        _ = (N : ℝ) * ∑ u ∈ A, w u := (Finset.mul_sum _ _ _).symm
        _ = (N : ℝ) := by rw [hw_sum, mul_one]
    exact_mod_cast hreal
  have hk_sum : ∑ s ∈ A, k s = N := by
    rw [← Finset.add_sum_erase A k hs₀A]
    simp only [k, ↓reduceIte]
    have herase : ∑ u ∈ A.erase s₀, (if u = s₀ then N - ∑ v ∈ A.erase s₀, ⌊(N : ℝ) * w v⌋₊
        else ⌊(N : ℝ) * w u⌋₊) = ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [ite_eq_right_iff]
      exact fun heq ↦ False.elim (Finset.ne_of_mem_erase hu heq)
    rw [herase]
    exact Nat.sub_add_cancel hk_sum_erase
  let r : S → ℚ := fun s ↦ if s ∈ A then (k s : ℚ) / (N : ℚ) else 0
  have hr_nonneg : ∀ s : S, 0 ≤ r s := fun s ↦ by
    simp only [r]
    split_ifs
    · positivity
    · exact le_rfl
  have hr_sum : ∑ s ∈ A, r s = 1 := by
    calc ∑ s ∈ A, r s
        = ∑ s ∈ A, (k s : ℚ) / (N : ℚ) := Finset.sum_congr rfl fun s hs ↦ by
            rw [ite_eq_left_iff]
            exact fun hns ↦ False.elim (hns hs)
      _ = (∑ s ∈ A, (k s : ℚ)) / (N : ℚ) := (Finset.sum_div _ _ _).symm
      _ = ((∑ s ∈ A, k s : ℕ) : ℚ) / (N : ℚ) := by norm_cast
      _ = (N : ℚ) / (N : ℚ) := by rw [hk_sum]
      _ = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  let p' : PMF S := PMF.ofFinset (fun s ↦ ENNReal.ofReal ((r s : ℝ))) A
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ Rat.cast_nonneg.mpr (hr_nonneg s))]
      have hcast : (∑ s ∈ A, (r s : ℝ)) = ((∑ s ∈ A, r s : ℚ) : ℝ) := by push_cast; rfl
      rw [hcast, hr_sum, Rat.cast_one, ENNReal.ofReal_one])
    (fun s hs ↦ by simp [r, hs])
  have hp'_apply : ∀ s : S, p' s = ENNReal.ofReal ((r s : ℝ)) := fun _ ↦ rfl
  have hp'_toReal : ∀ s : S, (p' s).toReal = (r s : ℝ) := fun s ↦
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hr_nonneg s))
  have herr_erase : ∀ s ∈ A.erase s₀, |w s - (r s : ℝ)| ≤ 1 / (N : ℝ) := by
    intro s hs
    have hsA : s ∈ A := Finset.mem_of_mem_erase hs
    have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
    have hr_eq : (r s : ℝ) = (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) := by
      simp [r, k, hsA, hs_ne]
    rw [hr_eq]
    have hfl1 : (⌊(N : ℝ) * w s⌋₊ : ℝ) ≤ (N : ℝ) * w s :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (hw_nonneg s))
    have hfl2 : (N : ℝ) * w s - 1 < (⌊(N : ℝ) * w s⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle1 : (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) ≤ w s :=
      (div_le_iff₀ hN_real_pos).mpr (by linarith)
    have hle2 : w s ≤ (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div, le_div_iff₀ hN_real_pos]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr_s₀ : |w s₀ - (r s₀ : ℝ)| ≤ (A.card : ℝ) / (N : ℝ) := by
    have hdiff : w s₀ - (r s₀ : ℝ) = ∑ u ∈ A.erase s₀, ((r u : ℝ) - w u) := by
      have h1 : w s₀ + ∑ u ∈ A.erase s₀, w u = 1 := by
        rw [Finset.add_sum_erase A w hs₀A, hw_sum]
      have h2 : (r s₀ : ℝ) + ∑ u ∈ A.erase s₀, (r u : ℝ) = 1 := by
        have h2q : r s₀ + ∑ u ∈ A.erase s₀, r u = 1 := by
          rw [Finset.add_sum_erase A r hs₀A, hr_sum]
        exact_mod_cast h2q
      linarith [Finset.sum_sub_distrib (s := A.erase s₀) (fun u ↦ (r u : ℝ)) w]
    rw [hdiff]
    calc |∑ u ∈ A.erase s₀, ((r u : ℝ) - w u)|
        ≤ ∑ u ∈ A.erase s₀, |(r u : ℝ) - w u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)| :=
          Finset.sum_congr rfl fun u _ ↦ abs_sub_comm _ _
      _ ≤ ∑ _u ∈ A.erase s₀, (1 / (N : ℝ)) := Finset.sum_le_sum herr_erase
      _ = ((A.erase s₀).card : ℝ) * (1 / (N : ℝ)) := by simp
      _ ≤ (A.card : ℝ) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le)) (by positivity)
      _ = (A.card : ℝ) / (N : ℝ) := by ring
  have herr_w_r : ∑ s ∈ A, |w s - (r s : ℝ)| ≤ 2 * (A.card : ℝ) / (N : ℝ) := by
    rw [← Finset.add_sum_erase A (fun s ↦ |w s - (r s : ℝ)|) hs₀A]
    have her : ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)| ≤ (A.card : ℝ) / (N : ℝ) := by
      calc ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)|
          ≤ ∑ _u ∈ A.erase s₀, (1 / (N : ℝ)) := Finset.sum_le_sum herr_erase
        _ ≤ (A.card : ℝ) / (N : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            calc ((A.erase s₀).card : ℝ) * (1 / (N : ℝ))
                ≤ (A.card : ℝ) * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (by positivity)
              _ = (A.card : ℝ) / (N : ℝ) := by ring
    have htwice : (A.card : ℝ) / (N : ℝ) + (A.card : ℝ) / (N : ℝ) = 2 * (A.card : ℝ) / (N : ℝ) := by
      ring
    linarith
  have herr_p_w : ∑ s ∈ A, |(p s).toReal - w s| ≤ 1 - M := by
    have hpt : ∀ s ∈ A, |(p s).toReal - w s| = (p s).toReal * ((1 - M) / M) := by
      intro s hs
      have hws : w s = (p s).toReal / M := by
        simp only [w]
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      rw [hws]
      have hnonneg : 0 ≤ (p s).toReal / M - (p s).toReal := by
        have h1 : (p s).toReal ≤ (p s).toReal / M :=
          (le_div_iff₀ hM_pos).mpr (mul_le_of_le_one_right ENNReal.toReal_nonneg hM_le_one)
        linarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      field_simp [hM_pos.ne']
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
    change M * ((1 - M) / M) ≤ 1 - M
    rw [mul_div_cancel₀ _ hM_pos.ne']
  have hL1_A : ∑ s ∈ A, |(p s).toReal - (p' s).toReal| ≤ (1 - M) + 2 * (A.card : ℝ) / (N : ℝ) := by
    calc ∑ s ∈ A, |(p s).toReal - (p' s).toReal|
        = ∑ s ∈ A, |(p s).toReal - (r s : ℝ)| :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hp'_toReal s]
      _ ≤ ∑ s ∈ A, (|(p s).toReal - w s| + |w s - (r s : ℝ)|) :=
          Finset.sum_le_sum fun s _ ↦ abs_sub_le _ _ _
      _ = (∑ s ∈ A, |(p s).toReal - w s|) + (∑ s ∈ A, |w s - (r s : ℝ)|) :=
          Finset.sum_add_distrib
      _ ≤ (1 - M) + 2 * (A.card : ℝ) / (N : ℝ) := add_le_add herr_p_w herr_w_r
  have hsum_compl : (∑' s : S, if s ∈ A then 0 else (p s).toReal) = 1 - M := by
    have hsplit :
        (∑' s : S, if s ∈ A then (p s).toReal else 0) +
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) = ∑' s : S, (p s).toReal := by
      rw [← Summable.tsum_add]
      · refine tsum_congr fun s ↦ ?_
        split_ifs <;> ring
      · exact (pmf_summable_toReal_ex p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      · exact (pmf_summable_toReal_ex p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
    have hfin_eq : (∑' s : S, if s ∈ A then (p s).toReal else 0) = M := by
      rw [tsum_eq_sum (s := A)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      · intro s hs
        rw [ite_eq_right_iff]
        exact fun hys ↦ False.elim (hs hys)
    rw [hfin_eq, pmf_tsum_toReal_ex] at hsplit
    linarith
  have hL1_total : ∑' s : S, |(p s).toReal - (p' s).toReal| ≤ ε := by
    have hsum_abs : Summable fun s : S ↦ |(p s).toReal - (p' s).toReal| := by
      refine ((pmf_summable_toReal_ex p).add (pmf_summable_toReal_ex p')).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])
    have hsplit_abs :
        (∑' s : S, |(p s).toReal - (p' s).toReal|) =
          (∑ s ∈ A, |(p s).toReal - (p' s).toReal|) +
            (∑' s : S, if s ∈ A then 0 else (p s).toReal) := by
      have h1 : (∑' s : S, if s ∈ A then |(p s).toReal - (p' s).toReal| else 0) +
          (∑' s : S, if s ∈ A then 0 else |(p s).toReal - (p' s).toReal|) =
            ∑' s : S, |(p s).toReal - (p' s).toReal| := by
        rw [← Summable.tsum_add]
        · refine tsum_congr fun s ↦ ?_
          split_ifs <;> ring
        · exact hsum_abs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
        · exact hsum_abs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      have h2 : (∑' s : S, if s ∈ A then |(p s).toReal - (p' s).toReal| else 0) =
          ∑ s ∈ A, |(p s).toReal - (p' s).toReal| := by
        rw [tsum_eq_sum (s := A)]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [ite_eq_left_iff]
          exact fun hns ↦ False.elim (hns hs)
        · intro s hs
          rw [ite_eq_right_iff]
          exact fun hys ↦ False.elim (hs hys)
      have h3 : (∑' s : S, if s ∈ A then 0 else |(p s).toReal - (p' s).toReal|) =
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) := by
        refine tsum_congr fun s ↦ ?_
        by_cases hs : s ∈ A
        · simp [hs]
        · have hp'0 : (p' s).toReal = 0 := by simp [hp'_toReal s, r, hs]
          simp [hs, hp'0, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [← h1, h2, h3]
    rw [hsplit_abs, hsum_compl]
    have h1M : 1 - M < ε / 4 := by
      have : δ ≤ ε / 4 := min_le_left _ _
      linarith
    have h2N : 2 * (A.card : ℝ) / (N : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hN_real_pos]
      have hN1 : 8 * (A.card : ℝ) / ε < (N : ℝ) := by linarith
      have hmul : 8 * (A.card : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN1
      linarith
    linarith
  refine ⟨p', A, r, fun s hs ↦ by simp [p', PMF.ofFinset_apply_of_notMem _ _ hs],
    fun s hs ↦ by rw [ite_eq_right_iff]; exact fun hys ↦ False.elim (hs hys),
    hr_nonneg, hr_sum, hp'_apply, fun q ↦ ?_⟩
  rw [G.mixedPayoff_eq_tsum_left, G.mixedPayoff_eq_tsum_left]
  have hs1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q :=
    (pmf_summable_toReal_ex p).of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
  have hs2 : Summable fun s : S ↦ (p' s).toReal * G.mixedPayoff (pure s) q :=
    (pmf_summable_toReal_ex p').of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
  rw [← hs1.tsum_sub hs2]
  have hsum_abs : Summable fun s : S ↦ |(p s).toReal - (p' s).toReal| := by
    refine ((pmf_summable_toReal_ex p).add (pmf_summable_toReal_ex p')).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg])
  calc |∑' s : S, ((p s).toReal * G.mixedPayoff (pure s) q -
          (p' s).toReal * G.mixedPayoff (pure s) q)|
      ≤ ∑' s : S, |(p s).toReal * G.mixedPayoff (pure s) q -
          (p' s).toReal * G.mixedPayoff (pure s) q| :=
        norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    _ ≤ ∑' s : S, |(p s).toReal - (p' s).toReal| := by
        refine (hs1.sub hs2).norm.tsum_le_tsum (fun s ↦ ?_) hsum_abs
        simp only [← sub_mul, abs_mul,
          abs_of_nonneg (G.mixedPayoff_nonneg (pure s) q)]
        exact mul_le_of_le_one_right (abs_nonneg _) (G.mixedPayoff_le_one (pure s) q)
    _ ≤ ε := hL1_total


end P2mLib.Holzman

end Solutions_Lib_HolzmanExamples

-- vendored from Solutions.Lib.HolzmanTotally
section Solutions_Lib_HolzmanTotally

/- Ported from google-deepmind/formal-papers-2023, arxiv/2310.19314 (Apache-2.0), an AI-generated
   formalization of Holzman's paper, adapted to our Lean/Mathlib pin. -/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/



/-!
# Characterization of Totally Minimax Win-Lose Games

This module formalizes Section 3 of Ron Holzman, *"The minimax property in infinite two-person
win-lose games"* (`arXiv:2310.19314v1`), characterizing totally minimax games via absence of
larger number game (LNG) subgames and deriving explicit row/column counting criteria.

## Main declarations

- `P2mLib.Holzman.hasMinimaxProperty_of_isLNGFree`: every nonempty LNG-free
  win-lose game (over arbitrary strategy sets $S, T$) satisfies the minimax property.
- `P2mLib.Holzman.isTotallyMinimax_iff_isLNGFree`: a win-lose game $G = (S, T, \pi)$
  is totally minimax if and only if $G$ is LNG-free.
- `P2mLib.Holzman.isTotallyMinimax_of_counting_conditions`: any of the four row/column
  finiteness or boundedness conditions on $0$- or $1$-entries implies that $G$ is totally minimax.

## Source correspondence

- `\label{thm:31}`:
  `P2mLib.Holzman.isTotallyMinimax_iff_isLNGFree`,
  `P2mLib.Holzman.hasMinimaxProperty_of_isLNGFree`.
- `\label{cor:32}`: `P2mLib.Holzman.isTotallyMinimax_of_counting_conditions`.

## Formalization Notes

None.
-/


open scoped Cardinal ENNReal NNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace P2mLib.Holzman

/-! ### 1. Rational finitely-supported strategy enumeration and Step 1 approximation -/

section CountableCase

private lemma bddBelow_range_mixedPayoff_right_tm {S T : Type*} (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left_tm {S T : Type*} (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

private lemma bddAbove_range_inf_tm {S T : Type*} [Nonempty T] (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right_tm G p)
    ⟨pure (Classical.arbitrary T), rfl⟩).trans (G.mixedPayoff_le_one _ _)

private lemma bddBelow_range_sup_tm {S T : Type*} [Nonempty S] (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
    (le_csSup (bddAbove_range_mixedPayoff_left_tm G q) ⟨pure (Classical.arbitrary S), rfl⟩)

private lemma pmf_summable_toReal_tm {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_tm {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma mixedPayoff_eq_sum_of_finset_right_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) (F : Finset T) (hq : ∀ t ∉ F, q t = 0) :
    G.mixedPayoff p q = ∑ t ∈ F, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [G.mixedPayoff_eq_tsum_right]
  refine tsum_eq_sum (s := F) fun t ht ↦ ?_
  simp [hq t ht]

private lemma mixedPayoff_ge_of_forall_pure_right_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ t : T, c ≤ G.mixedPayoff p (pure t)) :
    c ≤ G.mixedPayoff p q := by
  rw [G.mixedPayoff_eq_tsum_right]
  have hsum1 : Summable fun t : T ↦ (q t).toReal * c :=
    (pmf_summable_toReal_tm q).mul_right c
  have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
      (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
      (pmf_summable_toReal_tm q)
  calc c = 1 * c := (one_mul c).symm
    _ = (∑' t : T, (q t).toReal) * c := by rw [pmf_tsum_toReal_tm]
    _ = ∑' t : T, (q t).toReal * c := tsum_mul_right.symm
    _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) :=
        hsum1.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hc t) ENNReal.toReal_nonneg) hsum2

private lemma mixedPayoff_le_of_forall_pure_left_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ s : S, G.mixedPayoff (pure s) q ≤ c) :
    G.mixedPayoff p q ≤ c := by
  rw [G.mixedPayoff_eq_tsum_left]
  have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
      (pmf_summable_toReal_tm p)
  have hsum2 : Summable fun s : S ↦ (p s).toReal * c :=
    (pmf_summable_toReal_tm p).mul_right c
  calc ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
      ≤ ∑' s : S, (p s).toReal * c :=
        hsum1.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_left (hc s) ENNReal.toReal_nonneg) hsum2
    _ = (∑' s : S, (p s).toReal) * c := tsum_mul_right
    _ = 1 * c := by rw [pmf_tsum_toReal_tm]
    _ = c := one_mul c

private lemma list_filter_decide_eq_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) (s : α) :
    l.filter (fun u ↦ decide (u = s)) = if s ∈ l then [s] else [] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.filter_cons]
    by_cases has : a = s
    · subst has
      have hnot : t.filter (fun u ↦ decide (u = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu hdec
        exact hnodup.1 ((of_decide_eq_true hdec) ▸ hu)
      simp [hnot]
    · simp [has, Ne.symm has, ih hnodup.2]

private noncomputable def pmfOfRatList {S : Type*} [Nonempty S] [DecidableEq S]
    (l : List (S × ℚ)) : PMF S :=
  let A : Finset S := (l.map Prod.fst).toFinset
  let r : S → ℚ := fun s ↦ ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum
  if h : (∀ s ∈ A, 0 ≤ r s) ∧ ∑ s ∈ A, r s = 1 then
    PMF.ofFinset (fun s ↦ ENNReal.ofReal ((r s : ℝ))) A
      (by
        have hr_real : ∑ s ∈ A, ((r s : ℝ)) = 1 := by exact_mod_cast h.2
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs ↦ Rat.cast_nonneg.mpr (h.1 s hs)),
          hr_real, ENNReal.ofReal_one])
      (by
        intro s hs
        have hnil : l.filter (fun x ↦ decide (x.1 = s)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hdec
          apply hs
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, of_decide_eq_true hdec⟩
        simp [r, hnil])
  else
    pure (Classical.arbitrary S)

private lemma pmfOfRatList_spec {S : Type*} [Nonempty S] [DecidableEq S]
    (p : PMF S) (A : Finset S) (r : S → ℚ)
    (hr_supp : ∀ s ∉ A, r s = 0)
    (hr_nonneg : ∀ s : S, 0 ≤ r s) (hr_sum : ∑ s ∈ A, r s = 1)
    (hp_eq : ∀ s : S, p s = ENNReal.ofReal ((r s : ℝ))) :
    pmfOfRatList (A.toList.map (fun s ↦ (s, r s))) = p := by
  let l : List (S × ℚ) := A.toList.map (fun s ↦ (s, r s))
  have hA : (l.map Prod.fst).toFinset = A := by
    have hmap : l.map Prod.fst = A.toList := by simp [l, Function.comp_def]
    rw [hmap, Finset.toList_toFinset]
  have hr : ∀ s : S, ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum = r s := by
    intro s
    have hfilt : (l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd =
        (A.toList.filter (fun u ↦ decide (u = s))).map r := by
      simp [l, List.filter_map, Function.comp_def]
    rw [hfilt, list_filter_decide_eq_nodup A.nodup_toList s]
    by_cases hs : s ∈ A
    · have hsl : s ∈ A.toList := Finset.mem_toList.mpr hs
      simp [hsl]
    · have hsl : s ∉ A.toList := by simpa using hs
      simp [hsl, hr_supp s hs]
  have hcond : (∀ s ∈ (l.map Prod.fst).toFinset,
      0 ≤ ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum) ∧
      ∑ s ∈ (l.map Prod.fst).toFinset,
        ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum = 1 := by
    refine ⟨fun s _ ↦ ?_, ?_⟩
    · rw [hr s]
      exact hr_nonneg s
    · rw [hA]
      calc ∑ s ∈ A, ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum
          = ∑ s ∈ A, r s := Finset.sum_congr rfl fun s _ ↦ hr s
        _ = 1 := hr_sum
  dsimp only [pmfOfRatList]
  split_ifs with hcond'
  · ext s
    change ENNReal.ofReal ((((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum : ℝ)) = p s
    rw [hr s, hp_eq s]
  · exact absurd hcond hcond'

lemma closure_step1_approx {S T : Type*} [Countable S] [Countable T]
    (G : Game S T) (hLNG : G.IsLNGFree)
    {z : T → Fin 2} (hz : z ∈ closure (Set.range fun s : S ↦ fun t : T ↦ G.payoff s t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : PMF S) (A : Finset S) (r : S → ℚ),
      (∀ s ∉ A, p s = 0) ∧
      (∀ s ∉ A, r s = 0) ∧
      (∀ s : S, 0 ≤ r s) ∧
      (∑ s ∈ A, r s = 1) ∧
      (∀ s : S, p s = ENNReal.ofReal ((r s : ℝ))) ∧
      (∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff p (pure t)) := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  obtain ⟨u, hu_range, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  choose sSeq hsSeq using hu_range
  have hlim : Tendsto (fun n : ℕ ↦ rowVec (sSeq n)) atTop (𝓝 z) := by
    have heq : (fun n : ℕ ↦ rowVec (sSeq n)) = u := funext hsSeq
    rwa [heq]
  have hpt : ∀ t : T, ∀ᶠ n : ℕ in atTop, G.payoff (sSeq n) t = z t := by
    intro t
    have ht := (tendsto_pi_nhds.mp hlim) t
    rwa [nhds_discrete, tendsto_pure] at ht
  let S' : Set S := Set.range sSeq
  let T' : Set T := {t : T | z t = 1}
  have hS'_ne : S'.Nonempty := ⟨sSeq 0, ⟨0, rfl⟩⟩
  have h0_ex : ∃ p₀ : PMF S, ∀ t : T, z t = 1 → 1 - ε / 2 ≤ G.mixedPayoff p₀ (pure t) := by
    by_cases hwin : ∃ s₀ : S', ∀ t : T', G.payoff s₀.1 t.1 = 1
    · obtain ⟨s₀, hs₀⟩ := hwin
      refine ⟨pure s₀.1, fun t ht ↦ ?_⟩
      rw [G.mixedPayoff_pure_pure, hs₀ ⟨t, ht⟩]
      simp only [Fin.val_one, Nat.cast_one]
      linarith
    · have hT'_inf : T'.Infinite := by
        intro hT'_fin
        have : Finite T' := hT'_fin.to_subtype
        have hev : ∀ᶠ n : ℕ in atTop, ∀ t : T', G.payoff (sSeq n) t.1 = 1 :=
          Filter.eventually_all.mpr fun t ↦ by
            filter_upwards [hpt t.1] with n hn
            exact hn.trans t.2
        obtain ⟨N, hN⟩ := hev.exists
        exact hwin ⟨⟨sSeq N, ⟨N, rfl⟩⟩, hN⟩
      have hS'_inf : S'.Infinite := by
        intro hS'_fin
        have : Finite S' := hS'_fin.to_subtype
        obtain ⟨s₀, hs₀_inf⟩ :=
          Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨sSeq n, ⟨n, rfl⟩⟩ : S'))
        have hs₀_set_inf : ((fun n : ℕ ↦ (⟨sSeq n, ⟨n, rfl⟩⟩ : S')) ⁻¹' {s₀}).Infinite :=
          Set.infinite_coe_iff.mp hs₀_inf
        refine hwin ⟨s₀, fun t ↦ ?_⟩
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpt t.1)
        have hnot_sub : ¬ ({n : ℕ | (⟨sSeq n, ⟨n, rfl⟩⟩ : S') = s₀} ⊆
            (Finset.range N : Set ℕ)) :=
          fun hsub ↦ hs₀_set_inf ((Finset.range N).finite_toSet.subset hsub)
        obtain ⟨n, hn_fib, hn_not_lt⟩ := Set.not_subset.mp hnot_sub
        have hn_ge : N ≤ n := not_lt.mp (by simpa using hn_not_lt)
        have hsn : sSeq n = s₀.1 := congrArg Subtype.val hn_fib
        rw [← hsn]
        exact (hN n hn_ge).trans t.2
      have : Nonempty S' := hS'_ne.to_subtype
      have : Nonempty T' := hT'_inf.nonempty.to_subtype
      have : Infinite S' := hS'_inf.to_subtype
      have : Infinite T' := hT'_inf.to_subtype
      have : Countable S' := inferInstance
      have : Countable T' := inferInstance
      let G' : Game S' T' := G.subgame S' T'
      have hcol_fin : ∀ t : T', (G'.colLoseSet t).Finite := by
        intro t
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpt t.1)
        refine (((Finset.range N).finite_toSet.image sSeq).preimage
          Subtype.val_injective.injOn).subset ?_
        intro s hs
        rw [G'.mem_colLoseSet_iff, Game.subgame_payoff] at hs
        obtain ⟨n, hsn⟩ := s.2
        refine ⟨n, ?_, hsn⟩
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        have h1 : G.payoff (sSeq n) t.1 = 1 := (hN n (not_lt.mp hge)).trans t.2
        rw [hsn, hs] at h1
        exact absurd h1 (by decide)
      obtain ⟨hl1, _, _, _⟩ :=
        minimax_eq_one_of_finite_colLoseSet G' hcol_fin (Game.IsLNGFree.subgame G hLNG S' T')
      have hlt : 1 - ε / 2 < G'.lowerValue := by
        rw [hl1]
        linarith
      rw [Game.lowerValue_def] at hlt
      obtain ⟨_, ⟨p', rfl⟩, hp'_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      refine ⟨p'.map Subtype.val, fun t ht ↦ ?_⟩
      have hle_inf : sInf (Set.range fun q' : PMF T' ↦ G'.mixedPayoff p' q') ≤
          G'.mixedPayoff p' (pure ⟨t, ht⟩) :=
        csInf_le ⟨0, by rintro _ ⟨q', rfl⟩; exact G'.mixedPayoff_nonneg p' q'⟩ ⟨pure ⟨t, ht⟩, rfl⟩
      have heq_pay :
          G'.mixedPayoff p' (pure ⟨t, ht⟩) = G.mixedPayoff (p'.map Subtype.val) (pure t) := by
        rw [Game.subgame_mixedPayoff]
        change G.mixedPayoff (p'.map Subtype.val) ((PMF.pure ⟨t, ht⟩).bind (pure ∘ Subtype.val)) = _
        rw [PMF.pure_bind]
        rfl
      linarith
  obtain ⟨p₀, hp₀⟩ := h0_ex
  obtain ⟨p, A, r, hp_supp, hr_supp, hr_nonneg, hr_sum, hp_eq, happrox⟩ :=
    exists_rat_finset_pmf_approx G p₀ (half_pos hε)
  refine ⟨p, A, r, hp_supp, hr_supp, hr_nonneg, hr_sum, hp_eq, fun t ht ↦ ?_⟩
  have h1 := hp₀ t ht
  have h2 := (abs_le.mp (happrox (pure t))).2
  linarith

private lemma hasMinimaxProperty_of_isLNGFree_countable {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T) (hLNG : G.IsLNGFree) :
    G.HasMinimaxProperty := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  let K : Set (T → Fin 2) := closure (Set.range rowVec)
  have hK_closed : IsClosed K := isClosed_closure
  obtain ⟨enumT, henumT⟩ := exists_surjective_nat T
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image enumT
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := fun n ↦
    ⟨enumT 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hF_sub : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n ↦
    Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))
  have hstep : ∀ n : ℕ,
      ∃ (vn : ℝ) (pn : PMF S) (qn : PMF T),
        0 ≤ vn ∧ vn ≤ 1 ∧
        (∀ t ∉ F n, qn t = 0) ∧
        (∀ t ∈ F n, vn ≤ G.mixedPayoff pn (pure t)) ∧
        (∀ s : S, G.mixedPayoff (pure s) qn ≤ vn) := by
    intro n
    obtain ⟨vn, pn, qn, hv0, hv1, _, hqF, hcol, hrow⟩ :=
      exists_finset_saddle_right G (F n) (hF_ne n)
    exact ⟨vn, pn, qn, hv0, hv1, hqF, hcol, hrow⟩
  choose vn pn qn hvn0 hvn1 hqnF hpn_col hqn_row using hstep
  have hanti : Antitone vn := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 : vn (n + 1) ≤ G.mixedPayoff (pn (n + 1)) (qn n) := by
      rw [mixedPayoff_eq_sum_of_finset_right_tm G (pn (n + 1)) (qn n) (F n) (hqnF n)]
      calc vn (n + 1)
          = (∑ t ∈ F n, (qn n t).toReal) * vn (n + 1) := by
            have htot_eq : (∑' t : T, (qn n t).toReal) = ∑ t ∈ F n, (qn n t).toReal :=
              tsum_eq_sum fun t ht ↦ by simp [hqnF n t ht]
            have htot : ∑ t ∈ F n, (qn n t).toReal = 1 := by
              rw [← htot_eq, pmf_tsum_toReal_tm]
            rw [htot, one_mul]
        _ = ∑ t ∈ F n, (qn n t).toReal * vn (n + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ F n, (qn n t).toReal * G.mixedPayoff (pn (n + 1)) (pure t) :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (hpn_col (n + 1) t (hF_sub n ht)) ENNReal.toReal_nonneg
    have h2 : G.mixedPayoff (pn (n + 1)) (qn n) ≤ vn n :=
      mixedPayoff_le_of_forall_pure_left_tm G (pn (n + 1)) (qn n) (hqn_row n)
    exact h1.trans h2
  let v : ℝ := ⨅ n : ℕ, vn n
  have hbdd : BddBelow (Set.range vn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hvn0 n⟩
  have hv_le : ∀ n : ℕ, v ≤ vn n := fun n ↦ ciInf_le hbdd n
  have hupper_le : G.upperValue ≤ v := by
    refine le_ciInf fun n ↦ ?_
    rw [G.upperValue_def]
    refine (csInf_le (bddBelow_range_sup_tm G) ⟨qn n, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left_tm G p (qn n) (hqn_row n)
  obtain ⟨enumL, henumL⟩ := exists_surjective_nat (List (S × ℚ))
  let f : ℕ → PMF S := fun i ↦ pmfOfRatList (enumL i)
  have hv_le_lower : v ≤ G.lowerValue := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hε_le_half : ε ≤ δ / 2 := min_le_left _ _
    obtain ⟨p_ε, hp_ε⟩ := exists_prokhorov_mixed_strategy G hK_closed pn
      (fun _ s _ ↦ subset_closure ⟨s, rfl⟩)
      (fun t ↦ by
        obtain ⟨k, hk⟩ := henumT t
        refine ⟨k, fun n hn ↦ (hv_le n).trans (hpn_col n t ?_)⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hk⟩)
      hε_le_one f
      (fun z hzK ↦ by
        obtain ⟨p, A, r, _, hr_supp, hr_nonneg, hr_sum, hp_eq, hgood⟩ :=
          closure_step1_approx G hLNG hzK hε_pos
        obtain ⟨i, hi⟩ := henumL (A.toList.map (fun s ↦ (s, r s)))
        refine ⟨i, fun t hzt ↦ ?_⟩
        have hfi : f i = p := by
          simp only [f, hi]
          exact pmfOfRatList_spec p A r hr_supp hr_nonneg hr_sum hp_eq
        rw [hfi]
        exact hgood t hzt)
    have hp_all : ∀ q : PMF T, v * (1 - ε) ≤ G.mixedPayoff p_ε q :=
      fun q ↦ mixedPayoff_ge_of_forall_pure_right_tm G p_ε q hp_ε
    have hlow_ge : v * (1 - ε) ≤ G.lowerValue := by
      rw [G.lowerValue_def]
      refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p_ε, rfl⟩)
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      exact hp_all q
    have hv_le_one : v ≤ 1 := (hv_le 0).trans (hvn1 0)
    have hv_diff : v ≤ v * (1 - ε) + ε := by nlinarith
    linarith
  rw [G.hasMinimaxProperty_def]
  exact le_antisymm G.lowerValue_le_upperValue (hupper_le.trans hv_le_lower)

end CountableCase

/-! ### 2. Reduction from arbitrary strategy sets to countable subgames (Theorem 3.1) -/

section GeneralCase

private structure StepState {S T : Type*} (G : Game S T) where
  p : PMF S
  q : PMF T
  A : Finset S
  B : Finset T
  hp_supp : ∀ s ∉ A, p s = 0
  hq_supp : ∀ t ∉ B, q t = 0
  hA_ne : A.Nonempty
  hB_ne : B.Nonempty

private lemma finset_support_nonempty_of_pmf {α : Type*} (p : PMF α) (A : Finset α)
    (hp : ∀ a ∉ A, p a = 0) : A.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ a : α, p a = 0 := fun a ↦ hp a (by simp [hemp])
  have hsum := p.tsum_coe
  simp_rw [h0, tsum_zero] at hsum
  exact zero_ne_one hsum

private noncomputable def restrictPMF {α : Type*} (p : PMF α) (U : Set α)
    (hsupp : ∀ a : α, p a ≠ 0 → a ∈ U) : PMF U :=
  ⟨fun x : U ↦ p x.1,
    (hasSum_subtype_iff_of_support_subset (f := fun a : α ↦ p a)
      (fun a ha ↦ hsupp a ha)).mpr p.hasSum_coe_one⟩

private lemma restrictPMF_map_val {α : Type*} (p : PMF α) (U : Set α)
    (hsupp : ∀ a : α, p a ≠ 0 → a ∈ U) :
    (restrictPMF p U hsupp).map Subtype.val = p := by
  classical
  ext a
  rw [PMF.map_apply]
  by_cases ha : a ∈ U
  · rw [tsum_eq_single ⟨a, ha⟩]
    · have hval : restrictPMF p U hsupp ⟨a, ha⟩ = p a := rfl
      rw [hval]
      simp
    · intro x hx
      have hne : a ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
      simp [hne]
  · have h0 : ∀ x : U, (if a = x.1 then restrictPMF p U hsupp x else 0) = 0 := by
      intro x
      have hne : a ≠ x.1 := fun h ↦ ha (h ▸ x.2)
      rw [ite_eq_right_iff]
      exact fun h ↦ False.elim (hne h)
    simp_rw [h0, tsum_zero]
    by_contra hp0
    exact ha (hsupp a (Ne.symm hp0))

private lemma exists_step0State {S T : Type*} [Nonempty S] [Nonempty T] (G : Game S T) :
    ∃ st : StepState G, ∀ s ∈ st.A, G.mixedPayoff (pure s) st.q ≤ G.lowerValue := by
  classical
  let s₀ : S := Classical.arbitrary S
  let A₀ : Finset S := {s₀}
  have hA₀_ne : A₀.Nonempty := ⟨s₀, Finset.mem_singleton_self s₀⟩
  obtain ⟨v₀, p', q₀, _, _, _, ⟨B₀, hq₀_supp⟩, hp'_col, hq₀_row⟩ :=
    exists_finset_saddle_left G A₀ hA₀_ne
  have hv₀_le : v₀ ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p', rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact mixedPayoff_ge_of_forall_pure_right_tm G p' q hp'_col
  refine ⟨⟨pure s₀, q₀, A₀, B₀, fun s hs ↦ ?_, hq₀_supp, hA₀_ne,
    finset_support_nonempty_of_pmf q₀ B₀ hq₀_supp⟩, fun s hs ↦ (hq₀_row s hs).trans hv₀_le⟩
  have hne : s ≠ s₀ := by simpa [A₀] using hs
  change PMF.pure s₀ s = 0
  rw [PMF.pure_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hne

private lemma exists_stepSuccState {S T : Type*} [Nonempty S] [Nonempty T] (G : Game S T)
    (st : StepState G) :
    ∃ st' : StepState G,
      st.A ⊆ st'.A ∧ st.B ⊆ st'.B ∧
      (∀ t ∈ st.B, G.upperValue ≤ G.mixedPayoff st'.p (pure t)) ∧
      (∀ s ∈ st'.A, G.mixedPayoff (pure s) st'.q ≤ G.lowerValue) := by
  classical
  obtain ⟨v₁, p_new, q_tmp, _, _, ⟨A_new, hp_supp⟩, _, hp_col, hq_row⟩ :=
    exists_finset_saddle_right G st.B st.hB_ne
  have hw_le : G.upperValue ≤ v₁ := by
    rw [Game.upperValue_def]
    refine (csInf_le (bddBelow_range_sup_tm G) ⟨q_tmp, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left_tm G p q_tmp hq_row
  let A_next : Finset S := st.A ∪ A_new
  have hA_sub : st.A ⊆ A_next := Finset.subset_union_left
  have hA_next_ne : A_next.Nonempty := st.hA_ne.mono hA_sub
  obtain ⟨v₂, p_tmp, q_new, _, _, _, ⟨B_new, hq_supp⟩, hp_col₂, hq_row₂⟩ :=
    exists_finset_saddle_left G A_next hA_next_ne
  have hv₂_le : v₂ ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p_tmp, rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact mixedPayoff_ge_of_forall_pure_right_tm G p_tmp q hp_col₂
  let B_next : Finset T := st.B ∪ B_new
  have hB_sub : st.B ⊆ B_next := Finset.subset_union_left
  have hB_next_ne : B_next.Nonempty := st.hB_ne.mono hB_sub
  refine ⟨⟨p_new, q_new, A_next, B_next,
    fun s hs ↦ hp_supp s fun hsA ↦ hs (Finset.mem_union_right _ hsA),
    fun t ht ↦ hq_supp t fun htB ↦ ht (Finset.mem_union_right _ htB),
    hA_next_ne, hB_next_ne⟩,
    hA_sub, hB_sub,
    fun t ht ↦ hw_le.trans (hp_col t ht),
    fun s hs ↦ (hq_row₂ s hs).trans hv₂_le⟩

private lemma tsum_split_finset_real {α : Type*} [DecidableEq α] (F : Finset α)
    (g : α → ℝ) (hg : Summable g) :
    (∑' a : α, g a) = (∑ a ∈ F, g a) + (∑' a : α, if a ∈ F then 0 else g a) := by
  have h1 : (∑' a : α, if a ∈ F then g a else 0) +
      (∑' a : α, if a ∈ F then 0 else g a) = ∑' a : α, g a := by
    rw [← Summable.tsum_add]
    · refine tsum_congr fun a ↦ ?_
      split_ifs <;> ring
    · exact (hg.indicator (F : Set α)).congr fun a ↦ by simp [Set.indicator_apply]
    · exact (hg.indicator (F : Set α)ᶜ).congr fun a ↦ by simp [Set.indicator_apply]
  have h2 : (∑' a : α, if a ∈ F then g a else 0) = ∑ a ∈ F, g a := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [ite_eq_left_iff]
      exact fun hna ↦ False.elim (hna ha)
    · intro a ha
      rw [ite_eq_right_iff]
      exact fun hya ↦ False.elim (ha hya)
  rw [← h1, h2]

/-- Every win-lose game $G = (S, T, \pi)$ with nonempty strategy sets that is LNG-free
satisfies the minimax property. -/
theorem hasMinimaxProperty_of_isLNGFree {S T : Type*} [Nonempty S] [Nonempty T]
    (G : Game S T) (hLNG : G.IsLNGFree) : G.HasMinimaxProperty := by
  classical
  by_contra hnot
  have hlt : G.lowerValue < G.upperValue :=
    lt_of_le_of_ne G.lowerValue_le_upperValue (by rwa [Game.hasMinimaxProperty_def] at hnot)
  let step0 : StepState G := Classical.choose (exists_step0State G)
  let stepSucc : StepState G → StepState G :=
    fun st ↦ Classical.choose (exists_stepSuccState G st)
  have hsucc_spec : ∀ st : StepState G,
      st.A ⊆ (stepSucc st).A ∧ st.B ⊆ (stepSucc st).B ∧
      (∀ t ∈ st.B, G.upperValue ≤ G.mixedPayoff (stepSucc st).p (pure t)) ∧
      (∀ s ∈ (stepSucc st).A, G.mixedPayoff (pure s) (stepSucc st).q ≤ G.lowerValue) :=
    fun st ↦ Classical.choose_spec (exists_stepSuccState G st)
  let seq : ℕ → StepState G := Nat.rec step0 (fun _ st ↦ stepSucc st)
  have hA_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).A ⊆ (seq n).A := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hsucc_spec _).1
  have hB_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).B ⊆ (seq n).B := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hsucc_spec _).2.1
  let S' : Set S := ⋃ k : ℕ, ((seq k).A : Set S)
  let T' : Set T := ⋃ k : ℕ, ((seq k).B : Set T)
  have hS'_cnt : S'.Countable := Set.countable_iUnion fun k ↦ (seq k).A.countable_toSet
  have hT'_cnt : T'.Countable := Set.countable_iUnion fun k ↦ (seq k).B.countable_toSet
  have hS'_ne : S'.Nonempty :=
    ⟨(seq 0).hA_ne.choose, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (seq 0).hA_ne.choose_spec⟩⟩
  have hT'_ne : T'.Nonempty :=
    ⟨(seq 0).hB_ne.choose, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (seq 0).hB_ne.choose_spec⟩⟩
  have : Nonempty S' := hS'_ne.to_subtype
  have : Nonempty T' := hT'_ne.to_subtype
  have : Countable S' := hS'_cnt.to_subtype
  have : Countable T' := hT'_cnt.to_subtype
  let G' : Game S' T' := G.subgame S' T'
  have hG'_min : G'.HasMinimaxProperty :=
    hasMinimaxProperty_of_isLNGFree_countable G' (Game.IsLNGFree.subgame G hLNG S' T')
  have hlow_le : G'.lowerValue ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p', rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum : HasSum (fun s' : S' ↦ (p' s').toReal) 1 := by
      rw [← pmf_tsum_toReal_tm p']
      exact (pmf_summable_toReal_tm p').hasSum
    obtain ⟨F, hF_mem⟩ :=
      (hsum.eventually (Ioo_mem_nhds (a := 1 - ε) (b := 1 + ε) (by linarith) (by linarith))).exists
    let idx : S' → ℕ := fun s' ↦ Classical.choose (Set.mem_iUnion.mp s'.2)
    have hidx : ∀ s' : S', s'.1 ∈ (seq (idx s')).A :=
      fun s' ↦ Finset.mem_coe.mp (Classical.choose_spec (Set.mem_iUnion.mp s'.2))
    let K : ℕ := F.sup idx
    let q' : PMF T' := restrictPMF (seq (K + 1)).q T' fun t ht ↦ by
      refine Set.mem_iUnion.mpr ⟨K + 1, Finset.mem_coe.mpr ?_⟩
      by_contra hnt
      exact ht ((seq (K + 1)).hq_supp t hnt)
    have hpay : G'.mixedPayoff p' q' =
        ∑' s' : S', (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q := by
      rw [Game.subgame_mixedPayoff, restrictPMF_map_val, G.mixedPayoff_map_left]
    have hsum_compl : (∑' s' : S', if s' ∈ F then 0 else (p' s').toReal) =
        1 - ∑ s' ∈ F, (p' s').toReal := by
      have hsp := tsum_split_finset_real F
        (fun s' : S' ↦ (p' s').toReal) (pmf_summable_toReal_tm p')
      rw [pmf_tsum_toReal_tm] at hsp
      linarith
    have hterm_sum : Summable fun s' : S' ↦
        (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q :=
      (pmf_summable_toReal_tm p').of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
    have hle_pay : G'.mixedPayoff p' q' ≤ G.lowerValue + ε := by
      rw [hpay, tsum_split_finset_real F _ hterm_sum]
      have hpart1 : (∑ s' ∈ F, (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤
          G.lowerValue := by
        calc ∑ s' ∈ F, (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q
            ≤ ∑ s' ∈ F, (p' s').toReal * G.lowerValue := by
              refine Finset.sum_le_sum fun s' hs' ↦
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hs'_in : s'.1 ∈ (seq (K + 1)).A :=
                hA_mono ((Finset.le_sup hs').trans (Nat.le_succ K)) (hidx s')
              exact (hsucc_spec (seq K)).2.2.2 s'.1 hs'_in
          _ = (∑ s' ∈ F, (p' s').toReal) * G.lowerValue := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * G.lowerValue := by
              have hle1 : ∑ s' ∈ F, (p' s').toReal ≤ 1 := by
                rw [← pmf_tsum_toReal_tm p']
                exact (pmf_summable_toReal_tm p').sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
              exact mul_le_mul_of_nonneg_right hle1 G.lowerValue_nonneg
          _ = G.lowerValue := one_mul _
      have hpart2 : (∑' s' : S', if s' ∈ F then 0 else
            (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤ ε := by
        have hsum_c1 : Summable fun s' : S' ↦ if s' ∈ F then 0 else
            (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q :=
          (pmf_summable_toReal_tm p').of_nonneg_of_le
            (fun s' ↦ by
              by_cases hs : s' ∈ F
              · simp [hs]
              · simp only [hs, ↓reduceIte]
                exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
            (fun s' ↦ by
              by_cases hs : s' ∈ F
              · simp [hs]
              · simp only [hs, ↓reduceIte]
                exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
        have hsum_c2 : Summable fun s' : S' ↦ if s' ∈ F then 0 else (p' s').toReal :=
          (pmf_summable_toReal_tm p').of_nonneg_of_le
            (fun s' ↦ by by_cases hs : s' ∈ F <;> simp [hs])
            (fun s' ↦ by by_cases hs : s' ∈ F <;> simp [hs])
        have hle_c : (∑' s' : S', if s' ∈ F then 0 else
              (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤
            ∑' s' : S', if s' ∈ F then 0 else (p' s').toReal :=
          hsum_c1.tsum_le_tsum (fun s' ↦ by
            by_cases hs : s' ∈ F
            · simp [hs]
            · simp only [hs, ↓reduceIte]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (G.mixedPayoff_le_one _ _)) hsum_c2
        rw [hsum_compl] at hle_c
        linarith [hF_mem.1]
      linarith
    have hbdd_q : BddBelow (Set.range fun q'' : PMF T' ↦ G'.mixedPayoff p' q'') :=
      ⟨0, by rintro _ ⟨q'', rfl⟩; exact G'.mixedPayoff_nonneg p' q''⟩
    exact (csInf_le hbdd_q ⟨q', rfl⟩).trans hle_pay
  have hup_ge : G.upperValue ≤ G'.upperValue := by
    rw [Game.upperValue_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q', rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum : HasSum (fun t' : T' ↦ (q' t').toReal) 1 := by
      rw [← pmf_tsum_toReal_tm q']
      exact (pmf_summable_toReal_tm q').hasSum
    obtain ⟨F, hF_mem⟩ :=
      (hsum.eventually (Ioo_mem_nhds (a := 1 - ε) (b := 1 + ε) (by linarith) (by linarith))).exists
    let idx : T' → ℕ := fun t' ↦ Classical.choose (Set.mem_iUnion.mp t'.2)
    have hidx : ∀ t' : T', t'.1 ∈ (seq (idx t')).B :=
      fun t' ↦ Finset.mem_coe.mp (Classical.choose_spec (Set.mem_iUnion.mp t'.2))
    let K : ℕ := F.sup idx
    let p' : PMF S' := restrictPMF (seq (K + 1)).p S' fun s hs ↦ by
      refine Set.mem_iUnion.mpr ⟨K + 1, Finset.mem_coe.mpr ?_⟩
      by_contra hns
      exact hs ((seq (K + 1)).hp_supp s hns)
    have hpay : G'.mixedPayoff p' q' =
        ∑' t' : T', (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) := by
      rw [Game.subgame_mixedPayoff, restrictPMF_map_val, G.mixedPayoff_map_right]
    have hterm_sum : Summable fun t' : T' ↦
        (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) :=
      (pmf_summable_toReal_tm q').of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
    have hge_pay : G.upperValue ≤ G'.mixedPayoff p' q' + ε := by
      rw [hpay, tsum_split_finset_real F _ hterm_sum]
      have hpart2_nonneg : 0 ≤ ∑' t' : T', if t' ∈ F then 0 else
          (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) :=
        tsum_nonneg fun t' ↦ by
          by_cases ht : t' ∈ F
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _)
      have hpart1 : (∑ t' ∈ F, (q' t').toReal) * G.upperValue ≤
          ∑ t' ∈ F, (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun t' ht' ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have ht'_in : t'.1 ∈ (seq K).B := hB_mono (Finset.le_sup ht') (hidx t')
        exact (hsucc_spec (seq K)).2.2.1 t'.1 ht'_in
      have hF_le1 : ∑ t' ∈ F, (q' t').toReal ≤ 1 := by
        rw [← pmf_tsum_toReal_tm q']
        exact (pmf_summable_toReal_tm q').sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
      have hdiff_le : (1 - ∑ t' ∈ F, (q' t').toReal) * G.upperValue ≤ ε := by
        calc (1 - ∑ t' ∈ F, (q' t').toReal) * G.upperValue
            ≤ (1 - ∑ t' ∈ F, (q' t').toReal) * 1 :=
              mul_le_mul_of_nonneg_left G.upperValue_le_one (by linarith)
          _ ≤ ε := by linarith [hF_mem.1]
      nlinarith
    have hbdd_p : BddAbove (Set.range fun p'' : PMF S' ↦ G'.mixedPayoff p'' q') :=
      ⟨1, by rintro _ ⟨p'', rfl⟩; exact G'.mixedPayoff_le_one p'' q'⟩
    have hle_sup := le_csSup hbdd_p ⟨p', rfl⟩
    rw [Game.upperValue_def] at hge_pay
    linarith
  rw [Game.hasMinimaxProperty_def] at hG'_min
  linarith

/-- A two-person win-lose game $G = (S, T, \pi)$ is totally minimax if and only if it is
LNG-free. -/
theorem isTotallyMinimax_iff_isLNGFree {S T : Type*} (G : Game S T) :
    G.IsTotallyMinimax ↔ G.IsLNGFree := by
  refine ⟨Game.IsTotallyMinimax.isLNGFree G, fun hLNG ↦ ?_⟩
  rw [Game.isTotallyMinimax_def]
  intro S' T' hS' hT'
  have : Nonempty S' := hS'.to_subtype
  have : Nonempty T' := hT'.to_subtype
  exact hasMinimaxProperty_of_isLNGFree (G.subgame S' T') (Game.IsLNGFree.subgame G hLNG S' T')

end GeneralCase


end P2mLib.Holzman

end Solutions_Lib_HolzmanTotally

-- vendored from Solutions.Lib.HolzmanBridge
section Solutions_Lib_HolzmanBridge

/-! Bridge between the Holzman mission's definitions (`WinLoseMinimax`: `Bool` payoff, values in
`ℝ≥0∞` as `⨆`/`⨅`) and the port of DeepMind's formalization (`P2mLib.Holzman`: `Fin 2` payoff,
real values as `sSup`/`sInf` of `toReal`). `toGame π` is the DeepMind game of a mission payoff;
the lemmas below translate payoffs, values, the minimax property, LNG-freeness and the set
families. -/

open scoped ENNReal

namespace P2mLib.Holzman.Bridge

open WinLoseMinimax

universe u v

variable {S : Type u} {T : Type v}

/-- The DeepMind game with the same payoff: `true ↦ 1`, `false ↦ 0`. -/
def toGame (π : S → T → Bool) : Game S T := ⟨fun s t ↦ if π s t then 1 else 0⟩

lemma toGame_payoff_val (π : S → T → Bool) (s : S) (t : T) :
    (((toGame π).payoff s t).val : ℝ≥0∞) = if π s t then 1 else 0 := by
  unfold toGame; by_cases h : π s t <;> simp [h]

lemma payoff_eq (π : S → T → Bool) (p : PMF S) (q : PMF T) :
    payoff π p q = (toGame π).mixedPayoffENN p q := by
  simp only [payoff, Game.mixedPayoffENN, toGame_payoff_val]

lemma payoff_ne_top (π : S → T → Bool) (p : PMF S) (q : PMF T) : payoff π p q ≠ ⊤ := by
  rw [payoff_eq]; exact Game.mixedPayoffENN_ne_top _ _ _

lemma payoff_le_one (π : S → T → Bool) (p : PMF S) (q : PMF T) : payoff π p q ≤ 1 := by
  rw [payoff_eq]; exact Game.mixedPayoffENN_le_one _ _ _

lemma payoff_toReal (π : S → T → Bool) (p : PMF S) (q : PMF T) :
    (payoff π p q).toReal = (toGame π).mixedPayoff p q := by
  rw [payoff_eq]; rfl

lemma payoff_eq_ofReal (π : S → T → Bool) (p : PMF S) (q : PMF T) :
    payoff π p q = ENNReal.ofReal ((toGame π).mixedPayoff p q) := by
  rw [← payoff_toReal, ENNReal.ofReal_toReal (payoff_ne_top π p q)]

lemma iInf_payoff_ne_top [Nonempty T] (π : S → T → Bool) (p : PMF S) :
    (⨅ q : PMF T, payoff π p q) ≠ ⊤ :=
  ne_top_of_le_ne_top (payoff_ne_top π p (PMF.pure (Classical.arbitrary T))) (iInf_le _ _)

lemma iSup_payoff_ne_top (π : S → T → Bool) (q : PMF T) :
    (⨆ p : PMF S, payoff π p q) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun p ↦ payoff_le_one π p q)

lemma iInf_payoff_toReal [Nonempty T] (π : S → T → Bool) (p : PMF S) :
    (⨅ q : PMF T, payoff π p q).toReal =
      sInf (Set.range fun q : PMF T ↦ (toGame π).mixedPayoff p q) := by
  rw [ENNReal.toReal_iInf (fun q ↦ payoff_ne_top π p q)]
  simp only [payoff_toReal]; rfl

lemma iSup_payoff_toReal [Nonempty S] (π : S → T → Bool) (q : PMF T) :
    (⨆ p : PMF S, payoff π p q).toReal =
      sSup (Set.range fun p : PMF S ↦ (toGame π).mixedPayoff p q) := by
  rw [ENNReal.toReal_iSup (fun p ↦ payoff_ne_top π p q)]
  simp only [payoff_toReal]; rfl

lemma lower_ne_top [Nonempty T] (π : S → T → Bool) :
    (⨆ p : PMF S, ⨅ q : PMF T, payoff π p q) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun p ↦
    (iInf_le _ (PMF.pure (Classical.arbitrary T))).trans (payoff_le_one ..))

lemma upper_ne_top [Nonempty T] (π : S → T → Bool) :
    (⨅ q : PMF T, ⨆ p : PMF S, payoff π p q) ≠ ⊤ :=
  ne_top_of_le_ne_top (iSup_payoff_ne_top π (PMF.pure (Classical.arbitrary T))) (iInf_le _ _)

lemma lower_toReal [Nonempty S] [Nonempty T] (π : S → T → Bool) :
    (⨆ p : PMF S, ⨅ q : PMF T, payoff π p q).toReal = (toGame π).lowerValue := by
  rw [ENNReal.toReal_iSup (fun p ↦ iInf_payoff_ne_top π p)]
  simp only [iInf_payoff_toReal]; rfl

lemma upper_toReal [Nonempty S] [Nonempty T] (π : S → T → Bool) :
    (⨅ q : PMF T, ⨆ p : PMF S, payoff π p q).toReal = (toGame π).upperValue := by
  rw [ENNReal.toReal_iInf (fun q ↦ iSup_payoff_ne_top π q)]
  simp only [iSup_payoff_toReal]; rfl

lemma lower_eq_ofReal [Nonempty S] [Nonempty T] (π : S → T → Bool) :
    (⨆ p : PMF S, ⨅ q : PMF T, payoff π p q) = ENNReal.ofReal (toGame π).lowerValue := by
  rw [← lower_toReal, ENNReal.ofReal_toReal (lower_ne_top π)]

lemma upper_eq_ofReal [Nonempty S] [Nonempty T] (π : S → T → Bool) :
    (⨅ q : PMF T, ⨆ p : PMF S, payoff π p q) = ENNReal.ofReal (toGame π).upperValue := by
  rw [← upper_toReal, ENNReal.ofReal_toReal (upper_ne_top π)]

lemma iInf_payoff_eq_ofReal [Nonempty T] (π : S → T → Bool) (p : PMF S) :
    (⨅ q : PMF T, payoff π p q) =
      ENNReal.ofReal (sInf (Set.range fun q : PMF T ↦ (toGame π).mixedPayoff p q)) := by
  rw [← iInf_payoff_toReal, ENNReal.ofReal_toReal (iInf_payoff_ne_top π p)]

lemma iSup_payoff_eq_ofReal [Nonempty S] (π : S → T → Bool) (q : PMF T) :
    (⨆ p : PMF S, payoff π p q) =
      ENNReal.ofReal (sSup (Set.range fun p : PMF S ↦ (toGame π).mixedPayoff p q)) := by
  rw [← iSup_payoff_toReal, ENNReal.ofReal_toReal (iSup_payoff_ne_top π q)]

lemma minimaxProperty_iff [Nonempty S] [Nonempty T] (π : S → T → Bool) :
    MinimaxProperty π ↔ (toGame π).HasMinimaxProperty := by
  show _ ↔ (toGame π).lowerValue = (toGame π).upperValue
  rw [MinimaxProperty, ← lower_toReal, ← upper_toReal]
  exact (ENNReal.toReal_eq_toReal_iff' (lower_ne_top π) (upper_ne_top π)).symm

lemma toGame_restrict (π : S → T → Bool) (S' : Set S) (T' : Set T) :
    toGame (restrict π S' T') = (toGame π).subgame S' T' := rfl

lemma totallyMinimax_iff (π : S → T → Bool) :
    TotallyMinimax π ↔ (toGame π).IsTotallyMinimax := by
  refine forall_congr' fun S' ↦ forall_congr' fun T' ↦ forall_congr' fun hS ↦
    forall_congr' fun hT ↦ ?_
  have := hS.to_subtype
  have := hT.to_subtype
  exact minimaxProperty_iff (restrict π S' T')

lemma lng_iff (s t : ℕ) (b : Bool) :
    lng s t = b ↔ largerNumberGame.payoff s t = if b then 1 else 0 := by
  simp only [lng, largerNumberGame_payoff]
  by_cases h : t ≤ s <;> cases b <;> simp [h]

lemma lngFree_iff (π : S → T → Bool) : LNGFree π ↔ (toGame π).IsLNGFree := by
  constructor
  · intro h S' T'
    refine ⟨fun e ↦ h ⟨S', T', e.fstEquiv, e.sndEquiv, fun s t ↦ ?_⟩⟩
    exact (lng_iff _ _ _).2 (e.map_payoff s t)
  · rintro h ⟨S', T', e₁, e₂, he⟩
    exact (h S' T').false ⟨e₁, e₂, fun s t ↦ (lng_iff _ _ _).1 (he s t)⟩

lemma rowWinSet_eq (π : S → T → Bool) (s : S) : (toGame π).rowWinSet s = rowSet π s := by
  ext t; simp only [Game.rowWinSet, rowSet, toGame, Set.mem_ofPred_eq]; cases π s t <;> simp

lemma colLoseSet_eq (π : S → T → Bool) (t : T) : (toGame π).colLoseSet t = colSet π t := by
  ext s; simp only [Game.colLoseSet, colSet, toGame, Set.mem_ofPred_eq]; cases π s t <;> simp

lemma B1down_eq (π : S → T → Bool) : (toGame π).rowWinDownFamily = B1down π := by
  ext A; simp only [Game.rowWinDownFamily, B1down, rowWinSet_eq, Set.mem_ofPred_eq]

lemma B2down_eq (π : S → T → Bool) : (toGame π).colLoseDownFamily = B2down π := by
  ext A; simp only [Game.colLoseDownFamily, B2down, colLoseSet_eq, Set.mem_ofPred_eq]

lemma ascendingUnionClosed_iff {α : Type*} (F : Set (Set α)) :
    AscendingUnionClosed F ↔ IsAscendingUnionClosed F :=
  ⟨fun h A hA hs ↦ h A hA (strictMono_nat_of_lt_succ hs),
    fun h A hA hs ↦ h A hA (fun n ↦ hs (Nat.lt_succ_self n))⟩

lemma payoff_eq_tsum_right (π : S → T → Bool) (p : PMF S) (q : PMF T) :
    payoff π p q = ∑' t, q t * payoff π p (pure t) := by
  simp only [payoff_eq]; exact Game.mixedPayoffENN_eq_tsum_right _ _ _

/-- Pushing player 2's mixed strategy forward along `g` is playing the game `π s (g b)`. -/
lemma payoff_map_right {β : Type*} (π : S → T → Bool) (g : β → T) (p : PMF S) (q : PMF β) :
    payoff π p (q.map g) = payoff (fun s b ↦ π s (g b)) p q := by
  classical
  simp only [payoff, PMF.map_apply]
  refine tsum_congr fun s ↦ ?_
  calc ∑' t, p s * (∑' b, if t = g b then q b else 0) * (if π s t then 1 else 0)
      = ∑' t, ∑' b, (if t = g b then p s * q b * (if π s (g b) then 1 else 0) else 0) := by
        refine tsum_congr fun t ↦ ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun b ↦ ?_
        by_cases h : t = g b
        · subst h; simp
        · simp [h]
    _ = ∑' b, ∑' t, (if t = g b then p s * q b * (if π s (g b) then 1 else 0) else 0) :=
        ENNReal.tsum_comm
    _ = ∑' b, p s * q b * (if π s (g b) then 1 else 0) :=
        tsum_congr fun b ↦ tsum_ite_eq (g b) _

end P2mLib.Holzman.Bridge

end Solutions_Lib_HolzmanBridge

universe u v

open P2mLib.Holzman P2mLib.Holzman.Bridge WinLoseMinimax Filter
open scoped ENNReal Topology

/-- A finite truncation has a value: von Neumann's theorem through `exists_finset_saddle_right`. -/
private lemma hasValue_trunc {S : Type u} {T : Type v} [Nonempty S] (π : S → T → Bool)
    (e : ℕ ≃ T) (n : ℕ) (hn : 1 ≤ n) : ∃ v : ℝ≥0∞, HasValue (trunc π e n) v := by
  classical
  have : Finite (truncSet e n) := ((Set.finite_Iio n).image e).to_subtype
  have := Fintype.ofFinite (truncSet e n)
  have hne : (Finset.univ : Finset (truncSet e n)).Nonempty :=
    ⟨⟨e 0, 0, Set.mem_Iio.2 hn, rfl⟩, Finset.mem_univ _⟩
  obtain ⟨v, p, q, -, -, -, -, hcol, hrow⟩ :=
    exists_finset_saddle_right (toGame (trunc π e n)) Finset.univ hne
  refine ⟨ENNReal.ofReal v, ⟨p, fun q' ↦ ?_⟩, ⟨q, fun p' ↦ ?_⟩⟩
  · rw [payoff_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal
      (mixedPayoff_ge_of_forall_pure_right _ p q' fun t ↦ hcol t (Finset.mem_univ t))
  · rw [payoff_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (mixedPayoff_le_of_forall_pure_left _ p' q hrow)

private lemma truncSet_mono {T : Type v} (e : ℕ ≃ T) {a b : ℕ} (hab : a ≤ b) :
    truncSet e a ⊆ truncSet e b :=
  Set.image_mono (Set.Iio_subset_Iio hab)

/-- Theorem 2.2, Step 2: the truncated games have values, which decrease and converge. -/
theorem solution {S : Type u} {T : Type v} [Countable S] [Infinite S]
    (π : S → T → Bool) (e : ℕ ≃ T) :
    (∀ n : ℕ, 1 ≤ n → ∃ v : ℝ≥0∞, HasValue (trunc π e n) v) ∧
      ∀ v : ℕ → ℝ≥0∞, (∀ n : ℕ, 1 ≤ n → HasValue (trunc π e n) (v n)) →
        AntitoneOn v (Set.Ici 1) ∧ ∃ w : ℝ≥0∞, w ≤ 1 ∧ Tendsto v atTop (𝓝 w) := by
  refine ⟨hasValue_trunc π e, fun v hv ↦ ?_⟩
  have hanti : AntitoneOn v (Set.Ici 1) := by
    intro a ha b hb hab
    obtain ⟨p, hp⟩ := (hv b hb).1
    obtain ⟨q, hq⟩ := (hv a ha).2
    calc v b ≤ payoff (trunc π e b) p (q.map (Set.inclusion (truncSet_mono e hab))) := hp _
      _ = payoff (trunc π e a) p q := payoff_map_right _ _ _ _
      _ ≤ v a := hq p
  refine ⟨hanti, ⨅ n, v (n + 1), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (hv 1 le_rfl).1
    exact (iInf_le _ 0).trans ((hp (PMF.pure ⟨e 0, 0, Nat.zero_lt_one, rfl⟩)).trans
      (payoff_le_one _ _ _))
  · refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_iInf fun a b hab ↦ ?_)
    exact hanti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
