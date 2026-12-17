-- Prove2me | solution 1 for StableFairRandom.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:23:16.486809+00:00
-- url     : https://prove2.me/submissions/9de51421-1fbd-4841-ad87-9f5c3b9e83da

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Definitions.hex_59.hex_02.Def_StableFairRandom_Reports
import Theorems.hex_3e.hex_8b.Thm_StableFairRandom_theorem_4_1
import Theorems.hex_25.hex_37.Thm_StableFairRandom_theorem_3_8
import Theorems.hex_a3.hex_d6.Thm_StableFairRandom_theorem_3_9
open StableFairRandom ConstrainedTrading
private theorem choice_agree {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (u v : (E → ℤ) → WithBot ℝ) (hu : DomInBox q u ∧ u 0 = 0)
    (hv : DomInBox q v ∧ v 0 = 0) (hm : MNatConcave u) (hn : MNatConcave v)
    (ord : ∀ s t, InBox q s → InBox q t → (u t ≤ u s ↔ v t ≤ v s)) : inducedChoice u = inducedChoice v := by
  have hd : ∀ s, InBox q s → detChoice u s = detChoice v s := by
    intro s hs
    have box (t : E → ℤ) (ht : 0 ≤ t) (hts : t ≤ s) : InBox q t :=
      fun e => ⟨ht e,(hts e).trans (hs e).2⟩
    ext t
    constructor
    · intro h
      exact ⟨h.1,h.2.1,fun z hz hzs => (ord t z (box t h.1 h.2.1) (box z hz hzs)).mp (h.2.2 z hz hzs)⟩
    · intro h
      exact ⟨h.1,h.2.1,fun z hz hzs => (ord t z (box t h.1 h.2.1) (box z hz hzs)).mpr (h.2.2 z hz hzs)⟩
  have hf := (theorem_4_1 q hq u v hu.2 hv.2 hm hn hu.1 hv.1).mp hd
  funext x
  have eq : fracChoice u x = fracChoice v x := by
    by_cases hx : 0 ≤ x
    · exact hf x hx
    · ext z
      exact ⟨fun h => (hx (h.1.trans h.2.1)).elim,fun h => (hx (h.1.trans h.2.1)).elim⟩
  classical
  exact congrArg (fun S : Set (E → ℝ) => if h : ∃ b, IsLorenzDominantIn S b then h.choose else 0) eq

private theorem market_agree {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M N : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) (h : N.CompatibleWith M) :
    N.agMarket = M.agMarket := by
  obtain ⟨hq,hN,hNN,w,f⟩ := h
  have W := hN.2.1
  have F := hN.2.2
  rw [hq] at W F
  change AGMarket.mk (fun i => inducedChoice (N.vW i)) (fun j => inducedChoice (N.vF j)) = _
  congr 1
  · exact funext fun i => choice_agree _ hM.1 _ _ (W i) (hM.2.1 i) (hNN.1 i) (hMN.1 i) (w i)
  · exact funext fun j => choice_agree _ hM.1 _ _ (F j) (hM.2.2 j) (hNN.2 j) (hMN.2 j) (f j)

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) :
    (∀ M₁ M₂ : Market I J, M₁.CompatibleWith M → M₂.CompatibleWith M →
      ∀ π, M₁.DSEAS π ↔ M₂.DSEAS π) ∧
    (∀ M₁ : Market I J, M₁.CompatibleWith M →
      (∀ i (x x' : J → ℝ), 0 ≤ x → 0 ≤ x' →
        (AGPref (M₁.agMarket.CW i) x x' ↔ AGPref (M.agMarket.CW i) x x')) ∧
      (∀ j (x x' : I → ℝ), 0 ≤ x → 0 ≤ x' →
        (AGPref (M₁.agMarket.CF j) x x' ↔ AGPref (M.agMarket.CF j) x x'))) ∧
    (∃ π, M.DSEAS π) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.workerLE a.1 b.1) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.firmLE a.1 b.1) := by
  refine ⟨?_,?_,theorem_3_9 M hM hMN⟩
  · intro N P hN hP π
    rw [← theorem_3_8 N hN.2.1 hN.2.2.1,← theorem_3_8 P hP.2.1 hP.2.2.1,
      market_agree M N hM hMN hN,market_agree M P hM hMN hP]
  · intro N hN
    rw [market_agree M N hM hMN hN]
    exact ⟨by intros; rfl,by intros; rfl⟩
