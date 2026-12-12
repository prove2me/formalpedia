-- Prove2me | solution 1 for OptORAM.optorama_cost
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.339916+00:00
-- url     : https://prove2.me/submissions/d40d87f0-2b96-4db6-b347-4df3f73e9710

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
theorem sA_eq (i : ℕ) : sA i = lA i + 3 * 2 ^ i := rfl
theorem lA_succ (i : ℕ) : lA (i + 1) = sA i + 3 * 2 ^ i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [lA, sA, pow_succ]; omega
theorem lA_mono {i j : ℕ} (h : i ≤ j) : lA i ≤ lA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  simp only [lA]; omega
theorem lkc_le : ∀ (n i : ℕ), lkc n i ≤ n * (i + n + 4)
  | 0, _ => by simp [lkc]
  | n + 1, i => by
    have := lkc_le n (i + 1)
    simp only [lkc]
    nlinarith
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
theorem two_pow_succ' (i : ℕ) : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
theorem icnt_succ_le : ∀ (n i c : ℕ), icnt n (i + 1) c ≤ 2 * icnt n i c
  | 0, _, _ => by simp [icnt]
  | n + 1, i, c => by
    have ih := icnt_succ_le n (i + 1) (c / 2)
    have e := two_pow_succ' i
    simp only [icnt]
    split_ifs <;> omega
theorem icnt_even (n d : ℕ) : icnt (n + 1) 0 (2 * d) = 12 := by
  simp [icnt]
theorem icnt_odd (n d : ℕ) : icnt (n + 1) 0 (2 * d + 1) = 18 + icnt n 1 d := by
  simp only [icnt]
  rw [if_pos (by omega), show (2 * d + 1) / 2 = d by omega]
  simp
theorem sum_icnt_pairs (n : ℕ) : ∀ D : ℕ,
    ∑ c ∈ Finset.range (2 * D), icnt (n + 1) 0 c = 30 * D + ∑ d ∈ Finset.range D, icnt n 1 d := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, icnt_even, icnt_odd]
    ring
theorem sum_icnt_le : ∀ (n C : ℕ), ∑ c ∈ Finset.range C, icnt n 0 c ≤ 30 * n * C
  | 0, C => by simp [icnt]
  | n + 1, C => by
    have hsh : ∀ D, ∑ d ∈ Finset.range D, icnt n 1 d ≤ 2 * (30 * n * D) := by
      intro D
      calc ∑ d ∈ Finset.range D, icnt n 1 d ≤ ∑ d ∈ Finset.range D, 2 * icnt n 0 d :=
            Finset.sum_le_sum fun d _ => icnt_succ_le n 0 d
        _ = 2 * ∑ d ∈ Finset.range D, icnt n 0 d := by rw [Finset.mul_sum]
        _ ≤ 2 * (30 * n * D) := by have := sum_icnt_le n D; omega
    obtain ⟨D, rfl | rfl⟩ := Nat.even_or_odd' C
    · rw [sum_icnt_pairs]
      have := hsh D
      nlinarith
    · rw [Finset.sum_range_succ, sum_icnt_pairs, icnt_even]
      have := hsh D
      nlinarith
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
namespace Machine
theorem halt_of_mem_support (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → M.step r' = .halt := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · next hs => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hs
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi
    · exact ih _ _ _ _ _ h
end Machine
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩
theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]
end OblivRAMLib
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
theorem vReg_val {j : ℕ} (hj : j < 1021) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 1024 by omega)]
end PerfORAM.EmbedR
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg
variable {w : ℕ}
theorem step_halt (a : APar w) (r : Regs w 1021) (h0 : phOf r = 0) (h1 : (r 1).val = 2 ^ w - 1) :
    (oramM a).step r = .halt := by
  simp only [oramM, deadM, accB]
  split_ifs
  · rfl
  · simp only [accStep]; rw [if_pos h0, if_pos h1]
section steps
variable (a : APar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_0 (h : phOf r = 0) (h1 : (r 1).val ≠ 2 ^ w - 1) : (oramM a).step r = skipOp (entU r) := by
  rw [step_nd a r hd]; simp only [accStep]; rw [if_pos h, if_neg h1]
theorem step_1 (h : phOf r = 1) (hp : pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pL (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_1g (h : phOf r = 1) (hp : ¬ (pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (lkU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_2 (h : phOf r = 2) : (oramM a).step r = svOp a.sbP spU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_3 (h : phOf r = 3) : (oramM a).step r = skipOp (lvU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_4 (h : phOf r = 4) : (oramM a).step r = ldOp (a.csb (lvOf r)) ldU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_5 (h : phOf r = 5) : (oramM a).step r = gcallOp hC9 (cLev a (ctrOf r) (lvOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_6 (h : phOf r = 6) : (oramM a).step r = svOp (a.csb (lvOf r)) svU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_7 (h : phOf r = 7) : (oramM a).step r = ldOp a.sbP riU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_8 (h : phOf r = 8) (hp : pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pI (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_8g (h : phOf r = 8) (hp : ¬ (pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (finU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_9 (h : phOf r = 9) : (oramM a).step r = skipOp (dueU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_11 (h : phOf r = 11) : (oramM a).step r = skipOp (ansU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
end steps
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg
variable {w : ℕ}
section steps
variable (a : APar w) (p : RPar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_10 (h : phOf r = 10) : (oramM (withR a p)).step r = skipOp (r10U r) := by
  rw [step_rb a p r hd (Or.inl h)]; simp (config := {decide := true}) only [rbStep, h, ite_true]
theorem step_12d (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CX (ctrOf r)) a.NP a.hNP (qX p.xa0 (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_12g (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : ¬ (pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gX p.xout (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_12e (h : phOf r = 12) (hx : ¬ lxOf r < p.nX) :
    (oramM (withR a p)).step r = skipOp (setLx (setPh r 13) 0) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
theorem step_13 (h : phOf r = 13) : (oramM (withR a p)).step r = svOp a.sbP spR r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_14 (h : phOf r = 14) : (oramM (withR a p)).step r = zC 14 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_15 (h : phOf r = 15) : (oramM (withR a p)).step r =
    cOp (p.cA (ctrOf r)) (fun r => setLv (setLx (setPh r 16) 0) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_19 (h : phOf r = 19) : (oramM (withR a p)).step r = zC 19 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_20 (h : phOf r = 20) : (oramM (withR a p)).step r =
    cOp (p.cB (ctrOf r)) (fun r => setLx (setPh r 21) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_21 (h : phOf r = 21) : (oramM (withR a p)).step r = zOp bnx r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_23 (h : phOf r = 23) : (oramM (withR a p)).step r =
    svOp (a.csb (p.tj (ctrOf r))) (fun r => setLx (setPh r 24) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_24 (h : phOf r = 24) : (oramM (withR a p)).step r = zC 24 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_25 (h : phOf r = 25) : (oramM (withR a p)).step r =
    cOp (p.cC (ctrOf r)) (fun r => setLx (setPh r 26) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_26 (h : phOf r = 26) : (oramM (withR a p)).step r = ldOp a.sbP bI r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_27d (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CB (ctrOf r)) a.NP a.hNP (qB p.bB (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_27g (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : ¬ (pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gB p.src (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_27e (h : phOf r = 27) (hx : ¬ lxOf r < p.nB (ctrOf r) + 1) :
    (oramM (withR a p)).step r = skipOp (setPh r 11) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
end steps
def R10 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 10 ∧ Ok c r
end Headline.Rebuild
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this
end Basic
section GateOf
variable {W : Type} [Inhabited W]
theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK
end GateOf
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit
section RecSwap
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]
theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _
end RecSwap
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit OptCompact
section SortNet
variable {w s n : ℕ}
theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this
theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _
theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _
theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK
end SortNet
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))
theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this
end Pass
section Shift
variable {W : Type}
theorem det_shiftC (d : ℕ) (c : Circuit W) (h : c.Deterministic) :
    (OptShuffleAux.shiftC c d).Deterministic := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
theorem arity_shiftC (d : ℕ) (c : Circuit W) {K : ℕ} (h : c.MaxArity K) :
    (OptShuffleAux.shiftC c d).MaxArity K := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
end Shift
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
theorem det_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).Deterministic :=
  det_shiftC d _ (det_netC _ _)
theorem arity_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))
theorem cost_sortS (s n d : ℕ) (key : Word w → ℕ) :
    (sortS s n d key).cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
  unfold sortS; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := s) key (network n).comparators
  have h2 := network_size_le n
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC s key (network n).comparators)
      ≤ (network n).comparators.length * (4 * s) := h1
    _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
          = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
        _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem netC_addr (s : ℕ) (key : Word w → ℕ) (n : ℕ) (hs : 0 < s) (cs : List (Comparator n)) :
    ∀ g ∈ netC s key cs, ∀ i, g.addr i < s * n := by
  intro g hg i
  simp only [netC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨c, _, rfl⟩, hg⟩ := hg
  simp only [compC, recSwapC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨j, _, rfl⟩, hg⟩ := hg
  unfold wordSwapC at hg
  split_ifs at hg with h
  · simp only [cswapC, opC, List.mem_singleton] at hg
    subst hg
    have hmem : ∀ a ∈ cellsJ s c.i c.j j.val, a < s * n := by
      intro a ha
      have hi := c.i.2; have hj := c.j.2; have hjs := j.2
      have e1 : s * c.i + j < s * n := by nlinarith
      have e2 : s * c.j + j < s * n := by nlinarith
      unfold cellsJ at ha
      split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
    exact hmem _ (List.get_mem _ _)
  · simp at hg
theorem addr_sortS (s n d : ℕ) (key : Word w → ℕ) (hs : 0 < s) :
    ∀ g ∈ sortS s n d key, ∀ i, d ≤ g.addr i ∧ g.addr i < d + s * n := by
  intro g hg i
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := netC_addr s key n hs _ g' hg' i
  simp [OptShuffleAux.shiftGate]; omega
end PerfORAM
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
theorem pos_append {c₁ c₂ : Circuit W} (h₁ : PosAr c₁) (h₂ : PosAr c₂) : PosAr (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg
theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne
theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this
theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g
theorem pos_shiftC (d : ℕ) (c : Circuit W) (h : PosAr c) : PosAr (OptShuffleAux.shiftC c d) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_netC (s : ℕ) (key : Word w → ℕ) {n : ℕ} (cs : List (Comparator n)) :
    PosAr (netC (w := w) s key cs) := by
  unfold netC; apply pos_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply pos_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs
  · unfold cswapC; apply pos_opC; unfold cellsJ; split_ifs <;> simp
  · exact pos_nil
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
theorem mem_six {d x : ℕ} : x ∈ six d ↔ d ≤ x ∧ x < d + 6 := by
  simp only [six, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_bpC (n + 1) (d + 3)) (det_opC _ _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_bpC (n + 1) (d + 3)) (arity_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [bpC, cost_nil]
  | n + 2, d => by
    simp only [bpC]; rw [cost_append, cxC, cost_opC]
    have := cost_bpC (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_bpC : ∀ (n d : ℕ), ∀ g ∈ bpC (w := w) d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [bpC] at hg
  | 1, _ => fun g hg => by simp [bpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [bpC, List.mem_append] at hg
    rcases hg with hg | hg
    · have := addr_bpC (n + 1) (d + 3) g hg i; omega
    · simp only [cxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
theorem cpG_t (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).t = src + a := by
  unfold cpG; split_ifs <;> rfl
theorem cpG_src (d2 n2 sc t m₁ m₂ src a : ℕ) (ha : a < 3 * (n2 + m₁ + m₂)) :
    ∀ x ∈ (cpG (w := w) d2 n2 sc t m₁ src a).src,
      (d2 ≤ x ∧ x < d2 + 3 * n2) ∨ (sc ≤ x ∧ x < sc + 3 * (m₁ + m₂)) := by
  intro x hx
  unfold cpG at hx
  split_ifs at hx with h1 h2 h3 <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;> omega
theorem cpG_len (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).src.length ≤ 2 := by
  unfold cpG; split_ifs <;> simp
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_bpC _ _))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    (cCc (w := w) d2 n2 sc t m₁ m₂ src).cost ≤
      9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂) := by
  rw [cCc, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src))
    (B := 3) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (n2 + m₁ + m₂) src (fun x => x.val)
  have h3 := cost_bpC (w := w) (n2 + m₁ + m₂) src
  unfold cpC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_bpC : ∀ (n d : ℕ), CkPos.PosAr (bpC (w := w) d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (pos_bpC (n + 1) (d + 3)) (CkPos.pos_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : CkPos.PosAr (cCc (w := w) d2 n2 sc t m₁ m₂ src) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append
    (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _)) (pos_bpC _ _))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    ∀ g ∈ cCc (w := w) d2 n2 sc t m₁ m₂ src, ∀ i,
      (src ≤ g.addr i ∧ g.addr i < src + 3 * (n2 + m₁ + m₂)) ∨ (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * n2) ∨
        (sc ≤ g.addr i ∧ g.addr i < sc + 3 * (m₁ + m₂)) := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cpC, CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
    obtain ⟨_, ⟨cg, ⟨a, ha, rfl⟩, rfl⟩, hg⟩ := hg
    rw [List.mem_range] at ha
    simp only [CExt.cellC, opC, List.mem_singleton] at hg
    subst hg
    have hm : (List.dedup ((cpG d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src)).get i ∈
        (cpG (w := w) d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src :=
      List.mem_dedup.1 (List.get_mem _ i)
    simp only [gateOf]
    rcases List.mem_cons.1 hm with h | h
    · rw [h, cpG_t]; left; omega
    · right; exact cpG_src d2 n2 sc t m₁ m₂ src a ha _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 (n2 + m₁ + m₂) src _ (by norm_num) g hg i
  · left; exact addr_bpC _ _ g hg i
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _)
    (det_append (det_bpC _ _) (CExt.det_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : CkPos.PosAr (cA1c (w := w) A W d1 dr) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG])
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG])))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    (cA1c (w := w) A W d1 dr).cost ≤
      12 * A.length + 10 ^ 65 * 3 * A.length * Nat.clog 2 A.length + 6 * A.length + 15 * A.length := by
  rw [cA1c, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (ldG (w := w) A W dr))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG]
  have h4 := CExt.cost_passC ((List.range (3 * A.length)).map (otG (w := w) W d1))
    (B := 5) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG]
  simp only [List.length_map, List.length_range] at h1 h4
  have h2 := PerfORAM.cost_sortS (w := w) 3 A.length W (fun x => x.val)
  have h3 := cost_bpC (w := w) A.length W
  unfold ldC otC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_passC {gs : List (CExt.CG (OblivRAM.Word w))} {g : OblivCircuit.Gate (OblivRAM.Word w)}
    (hg : g ∈ CExt.passC gs) (i : Fin g.k) : ∃ cg ∈ gs, g.addr i ∈ cg.t :: cg.src := by
  simp only [CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨cg, hcg, rfl⟩, hg⟩ := hg
  simp only [CExt.cellC, opC, List.mem_singleton] at hg
  subst hg
  exact ⟨cg, hcg, List.mem_dedup.1 (List.get_mem _ i)⟩
theorem addr_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    ∀ g ∈ cA1c (w := w) A W d1 dr, ∀ i,
      (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ (d1 ≤ g.addr i ∧ g.addr i < d1 + 3 * A.length) ∨
        ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    rcases hm with h | h | h | h
    · left; omega
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 A.length W _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h
    · right; left; omega
    all_goals (left; omega)
end Headline.CircA1
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).MaxArity 8 :=
  CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).cost ≤ 12 * A.length := by
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (gG (w := w) A W))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
  simp only [List.length_map, List.length_range] at h1
  unfold gC; omega
theorem addr_gC (A : List ℕ) (W : ℕ) : ∀ g ∈ gC (w := w) A W, ∀ i,
    (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  obtain ⟨cg, hcg, hm⟩ := CircA1.addr_passC hg i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
  rw [List.mem_range] at ha
  simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hm
  have hb : A.getD (a / 3) 0 ∈ A := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  rcases hm with h | h | h | h
  · left; omega
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
theorem cmpK_props (hC : PerfORAM.CompactStmt) (S W Q : ℕ) :
    (cmpK (w := w) hC S W Q).Deterministic ∧ (cmpK (w := w) hC S W Q).MaxArity 8 ∧
      (cmpK (w := w) hC S W Q).cost ≤ 2 * (2 ^ 1000 * 3 * S) ∧ CkPos.PosAr (cmpK (w := w) hC S W Q) ∧
      ∀ g ∈ cmpK (w := w) hC S W Q, ∀ i, (W ≤ g.addr i ∧ g.addr i < W + 3 * S) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * 3 * S) := by
  unfold cmpK
  split_ifs with h
  · obtain ⟨hd, ha, hc, hadr, -⟩ :=
      Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
    refine ⟨fun g hg => hd g (PerfORAM.mem_prune hg), fun g hg => ha g (PerfORAM.mem_prune hg),
      by rw [PerfORAM.prune_cost]; exact hc, fun g hg => ?_, fun g hg => hadr g (PerfORAM.mem_prune hg)⟩
    have := (List.mem_filter.1 hg).2
    simp only [ne_eq, decide_eq_true_eq] at this
    omega
  · exact ⟨det_nil, arity_nil 8, by simp [cost_nil], CkPos.pos_nil, fun g hg => by simp at hg⟩
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem pos_fillC (lo len : ℕ) : CkPos.PosAr (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) := by
  intro g hg; simp only [PerfORAM.Circ.fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg
  simp [PerfORAM.Circ.setGate]
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
theorem toReal_map {T β : Type} [Fintype T] [Nonempty T] (F : T → β) (y : β) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_eq_of_uprob {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : ∀ y, uprob (fun a => F a = y) = uprob (fun b => G b = y)) :
    (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G := by
  ext y
  have h1 := toReal_map F y
  have h2 := toReal_map G y
  rw [h y] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
theorem plc_props (c0 : Circuit (Word w)) (m B S Q : ℕ) (hk : c0.MaxArity 8)
    (hm : c0.MaxSample (2 ^ w)) (hB : c0.cost ≤ B) :
    (plc c0 m B S Q).MaxArity 8 ∧ (plc c0 m B S Q).MaxSample (2 ^ w) ∧
      (plc c0 m B S Q).cost ≤ c0.cost + 2 * B ∧ OblivRAMLib.CkPos.PosAr (plc c0 m B S Q) ∧
      (∀ g ∈ plc c0 m B S Q, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨ (Q ≤ g.addr i ∧ g.addr i < Q + B)) ∧
      (plc c0 m B S Q).length ≤ c0.cost + 2 * B := by
  unfold plc
  split_ifs with h
  · set c1 := fillC Q B (Word.zero w) ++ (renP c0 m B S Q h ++ fillC Q B (Word.zero w))
    have hc1 : c1.cost = c0.cost + 2 * B := by
      simp only [c1, cost_append, fillC_cost, renP, renC_cost, cmpC_cost]; ring
    have hmem : ∀ g ∈ c1, (g ∈ fillC Q B (Word.zero w)) ∨ g ∈ renP c0 m B S Q h := by
      intro g hg
      simp only [c1, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · exact Or.inl hg
      · exact Or.inr hg
      · exact Or.inl hg
    refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, fun g hg => ?_, fun g hg i => ?_, ?_⟩
    · rcases hmem g (mem_prune hg) with hg | hg
      · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
      · exact renC_arity (renC_arity hk _ _) _ _ g hg
    · rcases hmem g (mem_prune hg) with hg | hg
      · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
      · exact renC_sample (renC_sample hm _ _) _ _ g hg
    · rw [prune_cost, hc1]
    · have := (List.mem_filter.1 hg).2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    · rcases hmem g (mem_prune hg) with hg | hg
      · right; exact fillC_addr _ _ _ g hg i
      · simp only [renP, renC, List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have := cmpC_addr_lt c0 m g' hg' i
        have e : (renGate g' (placeMap m B S Q) (placeMap_inj m B S Q h)).addr i =
            placeMap m B S Q (g'.addr i) := rfl
        rw [e]
        unfold placeMap
        split_ifs with h1 h2
        · left; omega
        · right; omega
        · exfalso; omega
    · rw [← hc1]; exact prune_length c1
  · refine ⟨fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [Circuit.cost],
      fun g hg => by simp at hg, fun g hg => by simp at hg, by simp⟩
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem orp0_spec (hO : PerfORAM.ORPStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), orp0 hO n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * n * (Nat.clog 2 n + 1) ∧
      ∀ x : Fin n → Rec w 3, (PMF.uniformOfFintype c.Tape).map (fun t => OptShuffle.output c t x) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold orp0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hO w 3 n (by norm_num) h)
  refine ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => ?_⟩
  exact hp x y
theorem mul0_spec (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) (h : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), mul0 hM ns = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ x : Fin (∑ i, ns i) → Rec w 3,
        (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
        (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π) := by
  refine ⟨_, by unfold mul0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hM w 3 k ns (by norm_num) h)
  exact ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => hp x y⟩
def zR : Rec w 3 := fun _ => OblivRAM.Word.zero w
theorem rd0_spec (hR : Shuf.RDStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), rd0 hR n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * 3 * n ∧
      ∀ x : Fin n → Rec w 3, (∀ i, mkR (x i) = false → x i = zR) →
        (PMF.uniformOfFintype (Exch.Gs mkR x × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ ω.1.1)) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold rd0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hR w 3 n (by norm_num) mkW h)
  exact ⟨ha, hs, hc, fun x hx => Shuf.map_eq_of_uprob _ _ fun y => hp zR x y hx⟩
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
theorem adrL_length : (adrL ns bs).length = ∑ i, ns i := by simp [adrL]
end blocks
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
variable {ns bs rz W Q tb tSp nT}
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
end circ
end Headline.CircBS
namespace Headline.CircBS
open OblivCircuit OptCompactLib Headline.CircB
variable {w : ℕ}
def OkC (c : Circuit (OblivRAM.Word w)) : Prop :=
  c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ OblivRAMLib.CkPos.PosAr c
theorem okC_append {c₁ c₂ : Circuit (OblivRAM.Word w)} (h₁ : OkC c₁) (h₂ : OkC c₂) : OkC (c₁ ++ c₂) :=
  ⟨fun g hg => (List.mem_append.1 hg).elim (h₁.1 g) (h₂.1 g),
    fun g hg => (List.mem_append.1 hg).elim (h₁.2.1 g) (h₂.2.1 g),
    OblivRAMLib.CkPos.pos_append h₁.2.2 h₂.2.2⟩
theorem okC_det {c : Circuit (OblivRAM.Word w)} (hd : c.Deterministic) (ha : c.MaxArity 8)
    (hp : OblivRAMLib.CkPos.PosAr c) : OkC c :=
  ⟨ha, fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, hp⟩
theorem okC_fill (lo len : ℕ) : OkC (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) :=
  okC_det (PerfORAM.Circ.fillC_det _ _ _) (fun g hg => (PerfORAM.Circ.fillC_arity _ _ _ g hg).trans (by norm_num))
    (pos_fillC _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem okC_gC (A : List ℕ) (W : ℕ) : OkC (gC (w := w) A W) :=
  okC_det (det_gC _ _) (arity_gC _ _) (OblivRAMLib.CkPos.pos_passC _)
theorem okC_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : OkC (zBlk (w := w) bs rz) ∧
    (zBlk (w := w) bs rz).cost = ∑ i, rz i := by
  have : ∀ l : List (Fin k), OkC (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧ Circuit.cost (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w)
        (bs i) (rz i) (OblivRAM.Word.zero w)) = (l.map rz).sum := by
    intro l
    induction l with
    | nil => exact ⟨⟨fun g hg => by simp at hg, fun g hg => by simp at hg, fun g hg => by simp at hg⟩, rfl⟩
    | cons j l ih =>
      rw [List.flatMap_cons]
      refine ⟨okC_append (okC_fill _ _) ih.1, ?_⟩
      rw [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, ih.2]; simp
  refine ⟨(this _).1, ?_⟩
  unfold zBlk; rw [(this _).2, Fin.sum_univ_def]
section cost
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def costS : ℕ := 3 * Bo ns + 12 * Sz ns + 3 * Bm ns + 3 * Bc ns + tSp + 12 * nT + 3 * Br nT + Bq ns nT +
  3 * Sz ns + ∑ i, rz i
theorem cBs_props (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) :
    OkC (w := w) (cBs hO hM hC hR ns bs rz W Q tb tSp nT) ∧
      (cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT).cost ≤ costS ns rz tSp nT := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  obtain ⟨pO1, pO2, pO3, pO4, -, -⟩ := Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO
  obtain ⟨pM1, pM2, pM3, pM4, -, -⟩ := Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM
  obtain ⟨pR1, pR2, pR3, pR4, -, -⟩ := Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR
  obtain ⟨cd, ca, cc, cp, -⟩ := cmpK_props (w := w) hC (Sz ns) W Q
  obtain ⟨zok, zc⟩ := okC_zBlk (w := w) bs rz
  unfold cBs rest
  rw [hcO, hcM, hcR]
  refine ⟨?_, ?_⟩
  · exact okC_append ⟨pO1, pO2, pO4⟩ (okC_append (okC_gC _ _) (okC_append zok (okC_append ⟨pM1, pM2, pM4⟩
      (okC_append (okC_fill _ _) (okC_append (okC_det cd ca cp) (okC_append (okC_fill _ _)
      (okC_append (okC_gC _ _) (okC_append ⟨pR1, pR2, pR4⟩ (okC_append (okC_fill _ _)
      (okC_fill _ _))))))))))
  · simp only [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, zc]
    have h1 := cost_gC (w := w) (adrL ns bs) W
    rw [adrL_length] at h1
    have h3 := cost_gC (w := w) (cpA W (min nT (Sz ns))) tb
    rw [cpA_length] at h3
    have : min nT (Sz ns) ≤ nT := min_le_left _ _
    have cc' : (cmpK hC (Sz ns) W Q).cost ≤ 2 * Bc ns := cc
    have eO : cO.cost ≤ Bo ns := kO
    have eM : cM.cost ≤ Bm ns := kM
    have eR : cR.cost ≤ Br nT := kR
    have h1' : (gC (w := w) (adrL ns bs) W).cost ≤ 12 * Sz ns := h1
    unfold costS
    clear cc kO kM kR h1
    omega
end cost
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section addr
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
theorem addr_cBs (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) (hrz : ∀ i, 3 * ns i ≤ rz i) (hTs : 3 * nT ≤ tSp) :
    ∀ g ∈ cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT, ∀ i,
      (∃ j, bs j ≤ g.addr i ∧ g.addr i < bs j + rz j) ∨ (W ≤ g.addr i ∧ g.addr i < W + 3 * Sz ns) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + Bq ns nT) ∨ (tb ≤ g.addr i ∧ g.addr i < tb + tSp) := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  have pO := (Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO).2.2.2.2.1
  have pM := (Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM).2.2.2.2.1
  have pR := (Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR).2.2.2.2.1
  have hcA := (cmpK_props (w := w) hC (Sz ns) W Q).2.2.2.2
  have hB : Bo ns + Bm ns + Bc ns + Br nT = Bq ns nT := rfl
  have hc0 := hrz 0
  intro g hg i
  unfold cBs rest at hg
  rw [hcO, hcM, hcR] at hg
  simp only [List.mem_append] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · rcases pO g hg i with h | h
    · left; exact ⟨0, h.1, by omega⟩
    · right; right; left; omega
  · rcases addr_gC (adrL ns bs) W g hg i with h | ⟨b, hb, h⟩
    · right; left; rw [adrL_length] at h; exact h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      obtain ⟨i', h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
      have := hrz i'
      left; exact ⟨i', by omega, by omega⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hg
    left; exact ⟨j, PerfORAM.Circ.fillC_addr _ _ _ g hj i⟩
  · rcases pM g hg i with h | h
    · right; left; exact h
    · right; right; left; omega
  · have := PerfORAM.Circ.fillC_addr _ _ _ g hg i; right; right; left; omega
  · rcases hcA g hg i with h | h
    · right; left; exact h
    · right; right; left; have : Bc ns = 2 ^ 1000 * 3 * Sz ns := rfl; omega
  · right; right; right; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · have hk : min nT (Sz ns) ≤ nT := min_le_left _ _
    have hk2 : min nT (Sz ns) ≤ Sz ns := min_le_right _ _
    rcases addr_gC (cpA W (min nT (Sz ns))) tb g hg i with h | ⟨b, hb, h⟩
    · rw [cpA_length] at h; right; right; right; omega
    · simp only [cpA, List.mem_map, List.mem_range] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      right; left; omega
  · rcases pR g hg i with h | h
    · right; right; right; omega
    · right; right; left; omega
  · right; right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
end addr
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
section counter
variable (P0 K : ℕ)
variable {P0}
theorem div_acc (_hP : 0 < P0) {c : ℕ} (h : due P0 (c + 1) = false) : (c + 1) / P0 = c / P0 := by
  rw [Nat.succ_div, if_neg]; · rfl
  intro hd
  simp only [due, decide_eq_false_iff_not, not_and] at h
  exact h (Nat.succ_pos c) (Nat.mod_eq_zero_of_dvd hd)
theorem cDs_eq (hP : 0 < P0) : ∀ c, cDs (due P0) c = c % P0
  | 0 => by simp [cDs]
  | c + 1 => by
    simp only [cDs]
    by_cases hd : due P0 (c + 1) = true
    · rw [if_pos hd]
      simp only [due, decide_eq_true_eq] at hd
      exact hd.2.symm
    · rw [if_neg hd, cDs_eq hP c]
      have hd' : due P0 (c + 1) = false := by simpa using hd
      have e := div_acc hP hd'
      have h1 := Nat.mod_add_div (c + 1) P0
      have h2 := Nat.mod_add_div c P0
      rw [e] at h1; omega
end counter
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.CircAS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA Headline.CircA1
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_opC _ _ _) (det_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_opC _ _ _ (by simp [six])) (arity_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [fpC, cost_nil]
  | n + 2, d => by
    simp only [fpC]; rw [cost_append, fxC, cost_opC]
    have := cost_fpC Q T (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_fpC (Q T : ℕ) : ∀ (n d : ℕ), CkPos.PosAr (fpC (w := w) Q T d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [six])) (pos_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_fpC (Q T : ℕ) : ∀ (n d : ℕ), ∀ g ∈ fpC (w := w) Q T d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [fpC] at hg
  | 1, _ => fun g hg => by simp [fpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [fpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [fxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
    · have := addr_fpC Q T (n + 1) (d + 3) g hg i; omega
theorem mem_three {d x : ℕ} : x ∈ three d ↔ d ≤ x ∧ x < d + 3 := by
  simp only [three, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).Deterministic
  | 0, _ => det_nil
  | n + 1, d => det_append (det_opC _ _ _) (det_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).MaxArity 3
  | 0, _ => arity_nil 3
  | n + 1, d => arity_append (arity_opC _ _ _ (by simp [three])) (arity_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).cost ≤ 3 * n
  | 0, _ => le_of_eq rfl
  | n + 1, d => by
    simp only [mpC]; rw [cost_append, mrC, cost_opC]
    have := cost_mpC f n (d + 3); simp [three]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), CkPos.PosAr (mpC f d n)
  | 0, _ => CkPos.pos_nil
  | n + 1, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [three])) (pos_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), ∀ g ∈ mpC f d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [mpC] at hg
  | n + 1, d => fun g hg i => by
    simp only [mpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [mrC, opC, List.mem_singleton] at hg; subst hg
      have := mem_three.1 (List.get_mem (three d) i)
      simp only [gateOf]; omega
    · have := addr_mpC f n (d + 3) g hg i; omega
theorem glG_t (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).t = d + a := by
  unfold glG; split_ifs <;> rfl
theorem glG_len (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).src.length ≤ 3 := by
  unfold glG; split_ifs <;> simp
theorem glG_src (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) :
    ∀ x ∈ (glG (w := w) A d T a).src, ∃ b ∈ A, b ≤ x ∧ x < b + 3 := by
  intro x hx
  unfold glG at hx
  split_ifs at hx with h1
  · have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    exact ⟨_, hb, by omega, by omega⟩
  · simp at hx
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_append (det_bpC _ _)
    (det_append (det_fpC _ _ _ _) (det_append (det_mpC _ _ _) (PerfORAM.det_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (arity_append (fun g hg => (arity_fpC _ _ _ _ g hg).trans (by norm_num))
        (arity_append (fun g hg => (arity_mpC _ _ _ g hg).trans (by norm_num))
          (PerfORAM.arity_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    CkPos.PosAr (cA2s A nL d2 n2 Q T kp stamp) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_append (pos_fpC _ _ _ _) (CkPos.pos_append (pos_mpC _ _ _)
      (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).cost ≤
      27 * (A.length + n2) + 2 * (10 ^ 65 * 3 * (A.length + n2) * Nat.clog 2 (A.length + n2)) := by
  rw [cA2s, cost_append, cost_append, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (A.length + n2))).map (glG (w := w) A d2 T))
    (B := 4) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (A.length + n2) d2 (fun x => x.val)
  have h3 := cost_bpC (w := w) (A.length + n2) d2
  have h4 := cost_fpC (w := w) Q T (A.length + n2) d2
  have h5 := cost_mpC (w := w) (fmP Q T nL kp stamp) (A.length + n2) d2
  unfold glC; omega
theorem addr_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    ∀ g ∈ cA2s A nL d2 n2 Q T kp stamp, ∀ i,
      (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * (A.length + n2)) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    rcases List.mem_cons.1 hm with h | h
    · left; rw [h, glG_t]; omega
    · right; exact glG_src A d2 T a _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_fpC _ _ _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_mpC _ _ _ g hg i
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
end Headline.CircAS
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem vAdL_bound : ∀ (n i c : ℕ), ∀ b ∈ CircA1.vAdL n i c, b + 3 ≤ lA (i + n)
  | 0, i, c, b, hb => by simp [CircA1.vAdL] at hb
  | n + 1, i, c, b, hb => by
    simp only [CircA1.vAdL, List.mem_append] at hb
    rcases hb with hb | hb
    · split_ifs at hb
      · simp only [List.mem_map, List.mem_range] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        have h1 := lA_succ i
        have h2 := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
        rw [sA_eq] at h1
        omega
      · simp at hb
    · have := vAdL_bound n (i + 1) (c / 2) b hb
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      exact this
theorem vA_bound (p : RPar w) (lv xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) (h : lA lv ≤ xB) :
    ∀ b ∈ CircA1.vA p lv xB cD nEo c, p.xout ≤ b ∧ b + 3 ≤ p.xout + xB + 3 * nEo c := by
  intro b hb
  simp only [CircA1.vA, CircA1.vAd, List.mem_map, List.mem_append, List.mem_range] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  rcases hv with hv | ⟨j, hj, rfl⟩
  · have := vAdL_bound lv 0 (cD c) v hv
    rw [Nat.zero_add] at this
    omega
  · omega
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
variable (hC : AccC)
theorem lA_bB : lA I.lv ≤ I.bB := lA_mono (Nat.le_succ _)
theorem vAI_bound (c : ℕ) : ∀ b ∈ vAI I nT n2 m₁ m₂ c, I.zb ≤ b ∧ b + 3 ≤ I.zb + I.bB + 3 * (n2 + m₁ + m₂) := by
  intro b hb
  have h := vA_bound _ I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c (lA_bB I) b hb
  have := nEo_le I n2 m₁ m₂ c
  exact ⟨h.1, by have := h.2; change b + 3 ≤ I.zb + I.bB + 3 * nEo I n2 m₁ m₂ c at this; omega⟩
theorem cOff_eq : ∀ i, (mkI I nT n2 m₁ m₂ hC).cOff i = (mkZ I nT n2 m₁ m₂).cOff i
  | 0 => rfl
  | i + 1 => by simp only [IPar.cOff]; rw [cOff_eq i]; rfl
theorem cbase_eq : (mkI I nT n2 m₁ m₂ hC).toA.cbase = (mkZ I nT n2 m₁ m₂).toA.cbase := by
  funext i; show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 = (mkZ I nT n2 m₁ m₂).cOff i + 990
  rw [cOff_eq]
theorem cB_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cB c =
    CircBS.cBs hC.orp hC.multi hC.cmp hC.rd
      (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (aD1 I n2 m₁ m₂) (mkI I nT n2 m₁ m₂ hC).toA.cbase
        (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
      ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c))
      ((mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) := by
  rw [cbase_eq]; rfl
theorem cC_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cC c =
    CircC.cCc (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ((mkI I nT n2 m₁ m₂ hC).toR.tj c) m₁ m₂
      (mkI I nT n2 m₁ m₂ hC).toR.src := by
  rw [cbase_eq]; rfl
variable {I nT n2 m₁ m₂}
theorem cok_ofK {cc : PerfORAM.EmbedR.Circ w} (hk : CircBS.OkC cc) (hw : 18 < 2 ^ w)
    (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hk.2.2) hc, fun g hg => (hk.1 g hg).trans (by norm_num),
    hk.2.1, fun g hg => by have := hk.1 g hg; omega⟩
theorem cok_of {cc : PerfORAM.EmbedR.Circ w} (hd : cc.Deterministic) (ha : cc.MaxArity 8)
    (hp : CkPos.PosAr cc) (hw : 18 < 2 ^ w) (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hp) hc, fun g hg => (ha g hg).trans (by norm_num),
    fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, fun g hg => by have := ha g hg; omega⟩
theorem sortCost_mono {a b : ℕ} (h : a ≤ b) :
    12 * a + 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 12 * b + 10 ^ 65 * 3 * b * Nat.clog 2 b := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 10 ^ 65 * 3 * b * Nat.clog 2 b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h1
  omega
variable (I nT n2 m₁ m₂) in
def fA : ℕ :=
  (27 * (nV I (n2 + m₁ + m₂) + n2) +
    2 * (10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2))) +
    (12 * nV I (n2 + m₁ + m₂) + 10 ^ 65 * 3 * nV I (n2 + m₁ + m₂) * Nat.clog 2 (nV I (n2 + m₁ + m₂)) +
      21 * nV I (n2 + m₁ + m₂))
variable (I nT n2 m₁ m₂) in
def fB : ℕ := 4 * qS I nT (n2 + m₁ + m₂) + 15 * nBA I nT (n2 + m₁ + m₂) + 2 * ∑ i ∈ Finset.range I.K, I.cSp i +
  12 * ∑ i ∈ Finset.range I.K, nT i + 3 * nV I (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
def fC : ℕ := 9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
theorem cA_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cA c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).cost ≤ fA I n2 m₁ m₂ := by
  refine ⟨OptCompactLib.det_append (CircAS.det_cA2s _ _ _ _ _ _ _ _) (CircA1.det_cA1c _ _ _ _),
    OptCompactLib.arity_append (CircAS.arity_cA2s _ _ _ _ _ _ _ _) (CircA1.arity_cA1c _ _ _ _),
    CkPos.pos_append (CircAS.pos_cA2s _ _ _ _ _ _ _ _) (CircA1.pos_cA1c _ _ _ _), ?_⟩
  show OblivCircuit.Circuit.cost (_ ++ _) ≤ _
  rw [OptCompactLib.cost_append]
  have h1 := CircAS.cost_cA2s (w := w) (vAI I nT n2 m₁ m₂ c) (CircA1.vAdL I.lv 0 (cD I c)).length (aD2 I n2 m₁ m₂) n2
    (qQ I n2 m₁ m₂) (tT I) (kpS (mkZ I nT n2 m₁ m₂).toR c) stampE
  have h2 := CircA1.cost_cA1c (w := w) (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
    (drpS (mkZ I nT n2 m₁ m₂).toR c)
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  have hle : (vAI I nT n2 m₁ m₂ c).length + n2 ≤ nV I (n2 + m₁ + m₂) + n2 := by omega
  have h3 : 10 ^ 65 * 3 * ((vAI I nT n2 m₁ m₂ c).length + n2) * Nat.clog 2 ((vAI I nT n2 m₁ m₂ c).length + n2) ≤
      10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.clog_mono_right 2 hle)
  have h4 := sortCost_mono (show (vAI I nT n2 m₁ m₂ c).length ≤ nV I (n2 + m₁ + m₂) by omega)
  unfold fA; omega
variable (I nT n2 m₁ m₂) in
theorem cB_props (h : RHy I nT n2 m₁ m₂) (c : ℕ) : CircBS.OkC ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cB c).cost ≤ fB I nT n2 m₁ m₂ := by
  rw [cB_eq]
  have hL := bsl hC h c
  obtain ⟨hok, hc⟩ := CircBS.cBs_props hC.orp hC.multi hC.cmp hC.rd _ _ _ _ _ _ _ _ hL.hS hL.hnT
  refine ⟨hok, hc.trans ?_⟩
  have ht := tj_lt hC h c
  have h1 : (mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, I.cSp i :=
    Finset.single_le_sum (f := I.cSp) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have h2 : nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, nT i :=
    Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hr : ∑ i, CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c) i ≤
      3 * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range I.K, I.cSp i := by
    rw [CircBS.sum_blk]; have := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) I.cSp c; omega
  unfold CircBS.costS fB
  unfold CircBS.Bq at hq ⊢
  simp only [xsI] at hr hz hq ⊢
  omega
variable (I nT n2 m₁ m₂) in
theorem cC_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cC c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cC c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).cost ≤ fC n2 m₁ m₂ := by
  rw [cC_eq]
  exact ⟨CircC.det_cCc _ _ _ _ _ _ _, CircC.arity_cCc _ _ _ _ _ _ _, CircC.pos_cCc _ _ _ _ _ _ _,
    CircC.cost_cCc _ _ _ _ _ _ _⟩
theorem cok_all (h : RHy I nT n2 m₁ m₂) (hw : 18 < 2 ^ w) (hA : fA I n2 m₁ m₂ < 2 ^ w * 2 ^ w)
    (hB : fB I nT n2 m₁ m₂ < 2 ^ w * 2 ^ w) (hCc : fC n2 m₁ m₂ < 2 ^ w * 2 ^ w) (c : ℕ) :
    COk ((mkI I nT n2 m₁ m₂ hC).cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).cB c) ∧
      COk ((mkI I nT n2 m₁ m₂ hC).cC c) := by
  show COk ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    COk ((mkI I nT n2 m₁ m₂ hC).toR.cC c)
  obtain ⟨a1, a2, a3, a4⟩ := cA_props I nT n2 m₁ m₂ hC c
  obtain ⟨b1, b4⟩ := cB_props I nT n2 m₁ m₂ hC h c
  obtain ⟨c1, c2, c3, c4⟩ := cC_props I nT n2 m₁ m₂ hC c
  exact ⟨cok_of a1 a2 a3 hw (by omega), cok_ofK b1 hw (by omega), cok_of c1 c2 c3 hw (by omega)⟩
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
include h in
theorem K_le_N : 8 * KK N lam ≤ 2 ^ w := by
  have h1 := two_mul_le_pow (LL N - 1)
  have h2 := N_gt h; have h3 := L_ge h; have := h.hNw
  have : KK N lam ≤ LL N := by unfold KK; omega
  omega
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section bud
variable (w N lam : ℕ)
theorem RqP_mono {c c' : ℕ} (h : c ≤ c') : RqP N lam c ≤ RqP N lam c' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
theorem budP_mono {c c' : ℕ} (h : c ≤ c') : budP w N lam c ≤ budP w N lam c' :=
  min_le_min_left _ (Nat.mul_le_mul_left _ (RqP_mono N lam h))
theorem budP_lt (c : ℕ) : budP w N lam c < 2 ^ w * 2 ^ w := by
  have : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)
theorem cCB_le (i : ℕ) (hl : 1 ≤ ell lam) :
    cCBv N lam i ≤ 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 := by
  unfold cCBv
  have h1 : (1 : ℝ) ≤ (ell lam : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ell lam : ℝ) := by exact_mod_cast hl
    nlinarith
  have h2 : (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 ≤ (Nat.clog 2 (nTv N lam i) : ℝ) :=
    div_le_self (Nat.cast_nonneg _) h1
  have h3 : (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      ((2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := Nat.ceil_le.2 h3
  omega
end bud
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem w_big : 2 ^ 1200 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := w_ge h; omega)
omit h in
theorem clog_le_w {n : ℕ} (hn : n ≤ 2 ^ w) : Nat.clog 2 n ≤ w := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact hn
omit h in
theorem nT_leN (i : ℕ) : nTv N lam i ≤ N := min_le_right _ _
theorem ell_pos : 1 ≤ ell lam := by
  unfold ell
  have := h.hlam
  have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right this
  rw [Nat.log_pow (by norm_num)] at this; omega
theorem w_small : 2 ^ 1200 * (w + 2) ≤ 2 ^ w := by
  have hw := w_ge h
  have h1 : w + 2 ≤ 2 ^ (w - 1200) := by
    have h2 : 2 * (w - 1200) ≤ 2 ^ (w - 1200) := two_mul_le_pow _
    omega
  have e : 2 ^ w = 2 ^ 1200 * 2 ^ (w - 1200) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e]; exact Nat.mul_le_mul_left _ h1
theorem cCB_lt (i : ℕ) : cCBv N lam i < 2 ^ w * 2 ^ w := by
  have h1 := cCB_le N lam i (ell_pos h)
  have hn := nT_leN (N := N) (lam := lam) i
  have hN := h.hNw
  have hc : Nat.clog 2 (nTv N lam i) ≤ w := clog_le_w (by omega)
  have hs := w_small h
  have : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 < 2 ^ w * 2 ^ w := by
    have e : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) =
        nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) := by ring
    have h2 : 2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i)) ≤ 2 ^ 1200 * (w + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by omega)
    have h3 : nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) ≤ (2 ^ w / 32) * 2 ^ w :=
      Nat.mul_le_mul (by omega) (h2.trans hs)
    have h4 : (2 ^ w / 32) * 2 ^ w + 1 < 2 ^ w * 2 ^ w := by
      have hp : 2 ^ 1200 ≤ 2 ^ w := w_big h
      generalize 2 ^ w = X at hp ⊢
      have h5 : 32 ≤ X := le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ 1200 by norm_num)) hp
      have : X / 32 + 1 ≤ X := by omega
      have h6 := Nat.mul_le_mul_right X this
      rw [Nat.add_mul, Nat.one_mul] at h6
      omega
    omega
  omega
theorem cCL_lt (i : ℕ) : cCLv i < 2 ^ w * 2 ^ w := by
  have := w_big h
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold cCLv
  have : 2 ^ 1140 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have : 2 ≤ 2 ^ w := Nat.le_self_pow (by have := w_ge h; omega) 2
  generalize 2 ^ 1140 = a at *
  generalize 2 ^ 1200 = b at *
  generalize 2 ^ w = X at *
  nlinarith
end num
section circ
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem sortC_le {n : ℕ} (hn : n ≤ 2 ^ w) :
    45 * n + 10 ^ 65 * 3 * n * Nat.clog 2 n ≤ n * 2 ^ w := by
  have hc := clog_le_w (w := w) hn
  have hs := w_small h
  have h1 : 10 ^ 65 * 3 ≤ 2 ^ 1200 := by
    calc 10 ^ 65 * 3 ≤ 2 ^ 220 := by norm_num
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h45 : 45 ≤ 2 ^ 1200 := le_trans (by norm_num) h1
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  generalize Nat.clog 2 n = k at *
  have : 10 ^ 65 * 3 * n * k ≤ B * n * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have : B * n * k ≤ B * n * w := Nat.mul_le_mul_left _ hc
  have : 45 * n ≤ B * n := Nat.mul_le_mul_right _ h45
  have e : n * (B * (w + 2)) = B * n * w + 2 * (B * n) := by ring
  have : 45 * n + B * n * k ≤ n * (B * (w + 2)) := by omega
  have : n * (B * (w + 2)) ≤ n * X := Nat.mul_le_mul_left _ hs
  omega
end circ
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem nV_le : nV (bI hX hC h) (EE N lam) ≤ 2 * 2 ^ (LL N - 1) := by
  have h1 := pl0_lt h; have h2 := E_small h
  show 2 ^ (l0 lam + 1) + EE N lam ≤ _
  rw [pow_succ]; omega
theorem nBA_le : nBA (bI hX hC h) (nTv N lam) (EE N lam) ≤ 5 * N := by
  have h1 := nV_le hX hC h; have h2 := sum_nT h; have h3 := N_gt h
  show nV (bI hX hC h) (EE N lam) + ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ _
  omega
theorem n2_le : n2v N lam + mS lam + mS lam ≤ 2 ^ (LL N - 1) := by
  have := E_small h; unfold EE at this; omega
theorem fA_lt : fA (bI hX hC h) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nV_le hX hC h; have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have he : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) + _ ≤ _; omega
  have s1 := sortC_le h hv
  have s2 := sortC_le h he
  have hsum : 2 * (nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam) +
      nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < 2 ^ w := by
    show 2 * (nV (bI hX hC h) (EE N lam) + _) + nV (bI hX hC h) (EE N lam) < _; omega
  unfold fA
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize v + n2v N lam = e at *
  generalize 2 ^ w = X at *
  have : (2 * e + v) * X < X * X := Nat.mul_lt_mul_of_pos_right hsum (by omega)
  nlinarith
theorem fC_lt : fC (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have he : n2v N lam + mS lam + mS lam ≤ 2 ^ w := by omega
  have s := sortC_le h he
  have hl : n2v N lam + mS lam + mS lam < 2 ^ w := by omega
  unfold fC
  generalize n2v N lam + mS lam + mS lam = e at *
  generalize 2 ^ w = X at *
  have : e * X < X * X := Nat.mul_lt_mul_of_pos_right hl (by omega)
  nlinarith
theorem sum_cSp : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i ≤ 2 ^ 1142 * N := by
  have h1 := sum_nT h
  have h2 := E_small h; have h3 := N_gt h
  have e : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i =
      (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + KK N lam * (3 * (mS lam + mS lam)) := by
    unfold cSpv; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hK : KK N lam * (3 * (mS lam + mS lam)) ≤ EE N lam * 3 := by
    unfold EE n2v; nlinarith
  rw [e]
  have h5 : (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ (2 ^ 1140 + 3) * (3 * N) :=
    Nat.mul_le_mul_left _ h1
  have h6 : (2 ^ 1140 + 3) * (3 * N) + 3 * N ≤ 2 ^ 1142 * N := by
    have e4 : 2 ^ 1142 = 2 ^ 1140 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    have hq : 12 ≤ 2 ^ 1140 := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ 1140 by norm_num))
    rw [e4]
    generalize 2 ^ 1140 = q at *
    have h7 := Nat.mul_le_mul_right N hq
    have e5 : (q + 3) * (3 * N) + 3 * N = 3 * (q * N) + 12 * N := by ring
    have e6 : q * 4 * N = 4 * (q * N) := by ring
    omega
  omega
omit hX hC in
theorem K_le_w : KK N lam ≤ w := by
  have := h.hNw
  have hL : LL N ≤ w := by unfold LL; exact clog_le_w (by omega)
  unfold KK; omega
omit hX hC in
theorem sumW_le : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤ w * (3 * N) := by
  calc ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i
      ≤ ∑ i ∈ Finset.range (KK N lam), w * nTv N lam i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := K_le_w h; omega)
    _ = w * ∑ i ∈ Finset.range (KK N lam), nTv N lam i := by rw [Finset.mul_sum]
    _ ≤ w * (3 * N) := Nat.mul_le_mul_left _ (sum_nT h)
theorem qS_le : qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 2 ^ 1008 * (N * (w + 2)) := by
  have h1 := nBA_le hX hC h; have hv0 := nV_le hX hC h; have h3 := N_gt h; have h4 := h.hNw
  have hK := K_le_w h; have hW := sumW_le h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have hcl : Nat.clog 2 (nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) ≤ w := clog_le_w (by omega)
  have hA : nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 5 * N := h1
  unfold qS
  have eK : (bI hX hC h).K = KK N lam := rfl
  rw [eK]
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = A at *
  generalize Nat.clog 2 v = l at *
  generalize ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i = S at *
  generalize KK N lam = K at *
  have t1 : v * (l + 1) ≤ 2 * N * (w + 1) := Nat.mul_le_mul hv (by omega)
  have t2 : (K + 1) * v ≤ (w + 1) * (2 * N) := Nat.mul_le_mul (by omega) hv
  have e1 : 2 ^ 1003 * 3 * v * (l + 1) = 2 ^ 1003 * 3 * (v * (l + 1)) := by ring
  have e8 : (2 : ℕ) ^ 1008 = 2 ^ 1003 * 32 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
  have e2 : (2 : ℕ) ^ 1003 = 2 ^ 1000 * 8 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : (2 : ℕ) ^ 1002 = 2 ^ 1000 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [e1, e8, e3, e2]
  generalize (2 : ℕ) ^ 1000 = q at *
  have u1 := Nat.mul_le_mul_left (q * 8 * 3) t1
  have u2 := Nat.mul_le_mul_left (q * 8 * 3) (Nat.add_le_add t2 hW)
  have u3 := Nat.mul_le_mul_left (q * 3) hA
  have u4 := Nat.mul_le_mul_left (q * 4 * 3) hA
  have kq : q * N * (168 * w + 171) ≤ q * N * (256 * w + 512) := Nat.mul_le_mul_left _ (by omega)
  have key : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) ≤ q * 8 * 32 * (N * (w + 2)) := by
    have : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) = q * N * (168 * w + 171) := by ring
    have : q * 8 * 32 * (N * (w + 2)) = q * N * (256 * w + 512) := by ring
    omega
  omega
theorem fB_lt : fB (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nBA_le hX hC h; have h2 := sum_cSp h; have h3 := sum_nT h; have h4 := h.hNw
  have hq := qS_le hX hC h; have hws := w_small h; have hv0 := nV_le hX hC h; have h5 := N_gt h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  unfold fB
  show 4 * qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) +
    15 * nBA (bI hX hC h) (nTv N lam) (EE N lam) + 2 * ∑ i ∈ Finset.range (KK N lam), cSpv N lam i +
    12 * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + 3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < _
  have e1 : (2 : ℕ) ^ 1200 = 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]
  have e2 : (2 : ℕ) ^ 1142 ≤ 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e3 : (100 : ℕ) ≤ 2 ^ 192 := le_trans (by norm_num : (100 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = Qs at *
  generalize nBA (bI hX hC h) (nTv N lam) (EE N lam) = A at *
  generalize ∑ i ∈ Finset.range (KK N lam), cSpv N lam i = S at *
  generalize ∑ i ∈ Finset.range (KK N lam), nTv N lam i = T at *
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  rw [e1] at hws
  have ha : 1 ≤ (2 : ℕ) ^ 1008 := Nat.one_le_two_pow
  have hw2 := w_ge h
  generalize (2 : ℕ) ^ 1142 = d at *
  generalize (2 : ℕ) ^ 1008 = a at *
  generalize (2 : ℕ) ^ 192 = b at *
  generalize 2 ^ w = X at *
  have hN1 : 1 ≤ N := h.hN
  have f1 : Qs ≤ a * N * w + 2 * (a * N) := by
    have : a * (N * (w + 2)) = a * N * w + 2 * (a * N) := by ring
    omega
  have f2 : S ≤ a * b * N := le_trans h2 (Nat.mul_le_mul_right _ e2)
  have f3 : 100 * (a * N * w) ≤ a * b * N * w := by
    have := Nat.mul_le_mul_left (a * N * w) e3
    have e : a * b * N * w = a * N * w * b := by ring
    rw [e]; rw [Nat.mul_comm] at this; exact this
  have f4 : N ≤ a * N := Nat.le_mul_of_pos_left _ ha
  have f5 : 2 * (a * N) ≤ a * N * w := by
    have := Nat.mul_le_mul_left (a * N) (show 2 ≤ w by omega); rw [Nat.mul_comm] at this; exact this
  have k2 : 4 * Qs + 15 * A + 2 * S + 12 * T + 3 * v ≤ a * b * (N * (w + 2)) := by
    have e : a * b * (N * (w + 2)) = a * b * N * w + 2 * (a * b * N) := by ring
    omega
  have k3 : a * b * (N * (w + 2)) = a * b * (w + 2) * N := by ring
  have k4 : a * b * (w + 2) * N ≤ X * N := Nat.mul_le_mul_right _ hws
  have k5 : X * N < X * X := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
end inst
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem w990 : 990 < 2 ^ w := lt_of_lt_of_le (by norm_num) (le_trans
  (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 10 ≤ 1200 by norm_num)) (w_big h))
end hyp
section cap
theorem card_due_le (P0 c : ℕ) (hP : 0 < P0) :
    ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card ≤ c / P0 := by
  calc ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card
      ≤ (Finset.Icc 1 (c / P0)).card := by
        refine Finset.card_le_card_of_injOn (fun c' => c' / P0) ?_ ?_
        · intro c' hc'
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at hc'
          simp only [Finset.coe_Icc, Set.mem_Icc]
          obtain ⟨h1, h2, h3⟩ := hc'
          refine ⟨?_, Nat.div_le_div_right (by omega)⟩
          obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
          rw [Nat.mul_div_cancel_left q hP]
          rcases Nat.eq_zero_or_pos q with hq | hq
          · subst hq; simp at h2
          · exact hq
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a P0, ← Nat.div_add_mod b P0, ha.2.2, hb.2.2, hab]
    _ = c / P0 := by simp
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem xx_ge : 4 ≤ xx lam := by
  have h1 := ell_pos h
  have : 16 ≤ ell lam := by
    unfold ell
    have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right h.hlam
    rwa [Nat.log_pow (by norm_num)] at this
  unfold xx
  have : Nat.log 2 (2 ^ 4) ≤ Nat.log 2 (ell lam) := Nat.log_mono_right (by norm_num; omega)
  rwa [Nat.log_pow (by norm_num)] at this
end cap
end Headline.HBud
end
section
set_option autoImplicit false
namespace Headline.HAmort
open Headline.HSched Headline.Inst Headline.RInst
variable {w : ℕ}
theorem xlR_le (K r i : ℕ) (h : xlR K r i = true) : i ≤ tgt K r := by
  cases r with
  | zero => simp [xlR] at h
  | succ r =>
    simp only [xlR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with h1 | h1 <;> omega
theorem xl_le_tj (P0 K c i : ℕ) (h : xl P0 K c i = true) : i ≤ tj P0 K c := xlR_le K _ i h
theorem dvd_of_tgt {K r t : ℕ} (hr : r ≠ 0) (ht : tgt K r = t) : 2 ^ t ∣ r := by
  have h1 : t ≤ padicValNat 2 r := by unfold tgt at ht; omega
  exact (Nat.pow_dvd_pow 2 h1).trans pow_padicValNat_dvd
theorem card_tgt_le (P0 K T t : ℕ) (hP : 0 < P0) :
    ((Finset.range (T + 1)).filter (fun c => due P0 c = true ∧ tj P0 K c = t)).card ≤ T / (P0 * 2 ^ t) := by
  have hq : 0 < P0 * 2 ^ t := Nat.mul_pos hP (Nat.two_pow_pos t)
  calc ((Finset.range (T + 1)).filter (fun c => due P0 c = true ∧ tj P0 K c = t)).card
      ≤ (Finset.Icc 1 (T / (P0 * 2 ^ t))).card := by
        refine Finset.card_le_card_of_injOn (fun c => c / (P0 * 2 ^ t)) ?_ ?_
        · intro c hc
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at hc
          obtain ⟨hcT, ⟨hc0, hm⟩, htj⟩ := hc
          obtain ⟨r, rfl⟩ : P0 ∣ c := Nat.dvd_of_mod_eq_zero hm
          have hr : r ≠ 0 := by rintro rfl; simp at hc0
          have e : P0 * r / P0 = r := Nat.mul_div_cancel_left r hP
          have hd : 2 ^ t ∣ r := dvd_of_tgt hr (by unfold tj at htj; rw [e] at htj; exact htj)
          obtain ⟨s, rfl⟩ := hd
          have hs : s ≠ 0 := by rintro rfl; simp at hr
          rw [Finset.coe_Icc, Set.mem_Icc]
          show 1 ≤ P0 * (2 ^ t * s) / (P0 * 2 ^ t) ∧ P0 * (2 ^ t * s) / (P0 * 2 ^ t) ≤ T / (P0 * 2 ^ t)
          rw [show P0 * (2 ^ t * s) = P0 * 2 ^ t * s by ring, Nat.mul_div_cancel_left s hq]
          refine ⟨Nat.one_le_iff_ne_zero.2 hs, (Nat.le_div_iff_mul_le hq).2 ?_⟩
          rw [Nat.mul_comm, ← show P0 * (2 ^ t * s) = P0 * 2 ^ t * s by ring]; omega
        · intro c₁ h₁ c₂ h₂ e
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at h₁ h₂
          have d₁ : P0 * 2 ^ t ∣ c₁ := by
            obtain ⟨r, rfl⟩ : P0 ∣ c₁ := Nat.dvd_of_mod_eq_zero h₁.2.1.2
            have hr : r ≠ 0 := by rintro rfl; simp at h₁
            have e' : P0 * r / P0 = r := Nat.mul_div_cancel_left r hP
            obtain ⟨s, rfl⟩ := dvd_of_tgt (K := K) (t := t) hr (by have := h₁.2.2; unfold tj at this; rw [e'] at this; exact this)
            exact ⟨s, by ring⟩
          have d₂ : P0 * 2 ^ t ∣ c₂ := by
            obtain ⟨r, rfl⟩ : P0 ∣ c₂ := Nat.dvd_of_mod_eq_zero h₂.2.1.2
            have hr : r ≠ 0 := by rintro rfl; simp at h₂
            have e' : P0 * r / P0 = r := Nat.mul_div_cancel_left r hP
            obtain ⟨s, rfl⟩ := dvd_of_tgt (K := K) (t := t) hr (by have := h₂.2.2; unfold tj at this; rw [e'] at this; exact this)
            exact ⟨s, by ring⟩
          simp only at e
          rw [← Nat.div_mul_cancel d₁, ← Nat.div_mul_cancel d₂, e]
    _ = T / (P0 * 2 ^ t) := by simp
theorem amort (P0 K T : ℕ) (hP : 0 < P0) (hK : 0 < K) (f : ℕ → ℕ) :
    ∑ c ∈ (Finset.range (T + 1)).filter (fun c => due P0 c = true), f (tj P0 K c) ≤
      ∑ t ∈ Finset.range K, T / (P0 * 2 ^ t) * f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range (T + 1)).filter (fun c => due P0 c = true))
    (t := Finset.range K) (g := fun c => tj P0 K c) (fun c _ => Finset.mem_range.2 (tgt_lt hK _))]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2] : ∀ c ∈ _, f (tj P0 K c) = f t),
    Finset.sum_const, smul_eq_mul, Finset.filter_filter]
  exact Nat.mul_le_mul_right _ (card_tgt_le P0 K T t hP)
theorem sum_le_range (l : List ℕ) (K' : ℕ) (hn : l.Nodup) (hl : ∀ i ∈ l, i < K') (f : ℕ → ℕ) :
    (l.map f).sum ≤ ∑ i ∈ Finset.range K', f i := by
  rw [← List.sum_toFinset f hn]
  exact Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi)))
section cost
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
def qT (t : ℕ) : ℕ :=
  2 ^ 1003 * 3 * nV I (n2 + m₁ + m₂) * (Nat.clog 2 (nV I (n2 + m₁ + m₂)) + 1) +
    2 ^ 1003 * 3 * ((t + 2) * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * nT i) +
    2 ^ 1000 * 3 * (nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), nT i) + 2 ^ 1002 * 3 * nT t
def costT (t : ℕ) : ℕ :=
  4 * qT I nT n2 m₁ m₂ t + 15 * (nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), nT i) +
    2 * ∑ i ∈ Finset.range (t + 1), I.cSp i + 12 * nT t + 3 * nV I (n2 + m₁ + m₂)
variable {I nT n2 m₁ m₂} (hC : AccC)
theorem xs_le_tj (c : ℕ) : ∀ i ∈ xsI I nT n2 m₁ m₂ hC c, i < (mkI I nT n2 m₁ m₂ hC).toR.tj c + 1 := by
  intro i hi
  simp only [xsI, CircBS.xsF, List.mem_filter] at hi
  exact Nat.lt_succ_of_le (xl_le_tj I.P0 I.K c i hi.2)
theorem xs_nodup (c : ℕ) : (xsI I nT n2 m₁ m₂ hC c).Nodup := (xs_pw hC c).imp (fun h => Nat.ne_of_lt h)
theorem cB_costT (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ((mkI I nT n2 m₁ m₂ hC).toR.cB c).cost ≤ costT I nT n2 m₁ m₂ ((mkI I nT n2 m₁ m₂ hC).toR.tj c) := by
  rw [cB_eq]
  have hL := bsl hC h c
  obtain ⟨-, hc⟩ := CircBS.cBs_props hC.orp hC.multi hC.cmp hC.rd _ _ _ _ _ _ _ _ hL.hS hL.hnT
  refine hc.trans ?_
  set t := (mkI I nT n2 m₁ m₂ hC).toR.tj c with ht
  have hlt := xs_le_tj hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hnd := xs_nodup hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hn := n1_le I nT n2 m₁ m₂ c
  have hs1 := sum_le_range (xsI I nT n2 m₁ m₂ hC c) (t + 1) hnd hlt nT
  have hs2 := sum_le_range (xsI I nT n2 m₁ m₂ hC c) (t + 1) hnd hlt I.cSp
  have hs3 := sum_le_range (xsI I nT n2 m₁ m₂ hC c) (t + 1) hnd hlt (fun i => (t + 1 - i) * nT i)
  have h1 : I.cSp t ≤ ∑ i ∈ Finset.range (t + 1), I.cSp i :=
    Finset.single_le_sum (f := I.cSp) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self _))
  have h2 : nT t ≤ ∑ i ∈ Finset.range (t + 1), nT i :=
    Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self _))
  have hz : CircBS.Sz (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤ nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), nT i := by
    show ∑ i, _ ≤ _
    rw [CircBS.sum_blk]; omega
  have hlen : (xsI I nT n2 m₁ m₂ hC c).length ≤ t + 1 := by
    have := List.Nodup.length_le_card (l := (xsI I nT n2 m₁ m₂ hC c).attach.map fun i => (⟨i.1, hlt i.1 i.2⟩ : Fin (t + 1)))
      ((List.nodup_attach.2 hnd).map (fun a b e => Subtype.ext (by simpa using congrArg Fin.val e)))
    simpa using this
  have ho : CircBS.Bo (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1003 * 3 * nV I (n2 + m₁ + m₂) * (Nat.clog 2 (nV I (n2 + m₁ + m₂)) + 1) := by
    unfold CircBS.Bo
    simp only [CircBS.blk_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
  have hm : CircBS.Bm (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1003 * 3 * ((t + 2) * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * nT i) := by
    unfold CircBS.Bm
    refine Nat.mul_le_mul_left _ ?_
    rw [Fin.sum_univ_succ]
    simp only [CircBS.blk_zero, CircBS.blk_succ, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
    have g1 : ((xsI I nT n2 m₁ m₂ hC c).length + 1) * n1 I nT n2 m₁ m₂ c ≤ (t + 2) * nV I (n2 + m₁ + m₂) :=
      Nat.mul_le_mul (by omega) (by omega)
    have g2 : ∑ j : Fin (xsI I nT n2 m₁ m₂ hC c).length, ((xsI I nT n2 m₁ m₂ hC c).length + 1 - ((j : ℕ) + 1)) * nT ((xsI I nT n2 m₁ m₂ hC c).get j) ≤
        ∑ j : Fin (xsI I nT n2 m₁ m₂ hC c).length, (fun i => (t + 1 - i) * nT i) ((xsI I nT n2 m₁ m₂ hC c).get j) := by
      refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
      have := idx_le (t + 1) (xsI I nT n2 m₁ m₂ hC c) (xs_pw hC c) hlt j j.2
      simp only [List.get_eq_getElem]; omega
    have g2' := g2.trans (le_of_eq (Fin.sum_univ_fun_getElem (xsI I nT n2 m₁ m₂ hC c) (fun i => (t + 1 - i) * nT i)))
    omega
  have hcq : CircBS.Bc (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1000 * 3 * (nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), nT i) := by
    unfold CircBS.Bc; exact Nat.mul_le_mul_left _ hz
  have hr : ∑ i, CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c) i ≤
      3 * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range (t + 1), I.cSp i := by
    rw [CircBS.sum_blk]; omega
  have hTs : (mkI I nT n2 m₁ m₂ hC).toA.cSp t = I.cSp t := rfl
  unfold CircBS.costS costT qT
  unfold CircBS.Bq CircBS.Br
  simp only [xsI] at hr hz ho hm hcq ⊢
  rw [hTs]
  omega
end cost
end Headline.HAmort
end
section
set_option autoImplicit false
namespace Headline.HCost
open OblivRAM Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
section triv
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem L_triv : 4 * (LL N - 1) < (xx lam + 1) * ell lam := by
  have h1 := N_gt h
  have h2 : (2 ^ (LL N - 1)) ^ 4 < (N + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : ell lam ^ ell lam ≤ (2 ^ (xx lam + 1)) ^ ell lam := Nat.pow_le_pow_left (ell_lt (lam := lam)).le _
  rw [← pow_mul] at h2 h3
  have ht' : (N + 1) ^ 4 < ell lam ^ ell lam := ht
  have h4 : 2 ^ ((LL N - 1) * 4) < 2 ^ ((xx lam + 1) * ell lam) := lt_of_lt_of_le (h2.trans ht') h3
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h4
  omega
theorem E6 : 6 * EE N lam ≤ 2 ^ l0 lam := by
  have hL := L_triv h ht
  have hl := ell_lt (lam := lam)
  have hx4 := xx_ge h
  set y := 2 ^ (xx lam + 1) with hy
  have hy32 : 32 ≤ y := by
    rw [hy]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ xx lam + 1 by omega))
  have hxy : xx lam + 1 ≤ y := (Nat.lt_two_pow_self).le
  have hK : KK N lam + 1 ≤ LL N := by
    have := l0_le h; have : 1 ≤ l0 lam := by unfold l0; omega
    unfold KK; omega
  have hE : 6 * EE N lam = 12 * (4 * (KK N lam + 1)) * (ell lam + 1) := by unfold EE n2v mS; ring
  have h1 : 4 * (KK N lam + 1) ≤ y * y + 4 := by
    have : (xx lam + 1) * ell lam ≤ y * y := Nat.mul_le_mul hxy hl.le
    omega
  have h2 : 12 * (4 * (KK N lam + 1)) * (ell lam + 1) ≤ 12 * (y * y + 4) * y :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have h3 : 12 * (y * y + 4) * y ≤ y ^ 4 := by
    have e : y ^ 4 = y * y * y * y := by ring
    have : 4 * y ≤ y * y := Nat.mul_le_mul_right _ (by omega)
    have : 12 * (y * y + 4) * y ≤ 13 * (y * y) * y := by nlinarith
    nlinarith
  have h4 : y ^ 4 ≤ 2 ^ l0 lam := by
    rw [hy, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by unfold l0; omega)
  omega
theorem rqR_le' : rqR N lam ≤ 25 * 2 ^ l0 lam := by
  have hE := E6 h ht
  have hb : bBv lam + 6 = 24 * 2 ^ l0 lam := by
    unfold bBv lA
    rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]
    have := Nat.two_pow_pos (l0 lam)
    omega
  unfold rqR NPv; omega
theorem NP_le' : NPv N lam ≤ 2 ^ (l0 lam + 5) := by
  have hE := E6 h ht
  have hb : bBv lam ≤ 24 * 2 ^ l0 lam := by
    unfold bBv lA; rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]; omega
  rw [pow_add]; unfold NPv; omega
theorem clogNP_le : Nat.clog 2 (NPv N lam) ≤ l0 lam + 5 := Nat.clog_le_of_le_pow (NP_le' h ht)
theorem nbB_le' : nbBv N lam ≤ l0 lam := by
  have hE := E6 h ht
  have h1 : EE N lam < 2 ^ l0 lam := by have := E_pos (N := N) (lam := lam); omega
  have : Nat.log 2 (EE N lam) < l0 lam :=
    Nat.log_lt_of_lt_pow (by have := E_pos (N := N) (lam := lam); omega) h1
  unfold nbBv
  omega
end triv
theorem sum_icnt_mod (n P : ℕ) (hP : 0 < P) :
    ∀ C, ∑ c ∈ Finset.range C, icnt n 0 (c % P) ≤ 30 * n * C := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
    by_cases hC : C ≤ P
    · rw [Finset.sum_congr rfl (fun c hc => by
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hc) hC)])]
      exact Headline.Dict.sum_icnt_le n C
    · obtain ⟨C', rfl⟩ : ∃ C', C = P + C' := ⟨C - P, by omega⟩
      rw [Finset.sum_range_add]
      have h1 : ∑ c ∈ Finset.range P, icnt n 0 (c % P) ≤ 30 * n * P := by
        rw [Finset.sum_congr rfl (fun c hc => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hc)])]
        exact Headline.Dict.sum_icnt_le n P
      have h2 := ih C' (by omega)
      have e : ∑ x ∈ Finset.range C', icnt n 0 ((P + x) % P) = ∑ x ∈ Finset.range C', icnt n 0 (x % P) :=
        Finset.sum_congr rfl (fun x _ => by rw [Nat.add_mod_left])
      rw [e, Nat.mul_add]
      exact Nat.add_le_add h1 h2
def Bq (N lam : ℕ) : ℕ := lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25
section rq
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem RqP_le' (c : ℕ) : RqP N lam c ≤ (c + 1) * Bq N lam := by
  have hP := Nat.two_pow_pos (l0 lam)
  have hR := rqR_le' h ht
  have hpt : ∀ c', rqC N lam c' ≤ (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + icnt (l0 lam + 1) 0 (c' % 2 ^ l0 lam) +
      (if due (2 ^ l0 lam) c' then rqR N lam else 0) := by
    intro c'; unfold rqC; rw [cDs_eq hP c']; omega
  unfold RqP
  refine (Finset.sum_le_sum fun c' _ => hpt c').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 := sum_icnt_mod (l0 lam + 1) (2 ^ l0 lam) hP (c + 1)
  have h2 : ∑ c' ∈ Finset.range (c + 1), (if due (2 ^ l0 lam) c' then rqR N lam else 0) ≤ 25 * c := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul]
    calc ((Finset.range (c + 1)).filter fun c' => due (2 ^ l0 lam) c' = true).card * rqR N lam
        ≤ (c / 2 ^ l0 lam) * (25 * 2 ^ l0 lam) := Nat.mul_le_mul (card_due_le _ c hP) hR
      _ = 25 * (c / 2 ^ l0 lam * 2 ^ l0 lam) := by ring
      _ ≤ 25 * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c _)
  unfold Bq
  have e : (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25) =
      (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + 30 * (l0 lam + 1) * (c + 1) + 25 * (c + 1) := by
    ring
  rw [e]
  omega
theorem Bq_le : Bq N lam ≤ 2 ^ 9 * xx lam ^ 2 := by
  have hx := xx_ge h
  have hn := nbB_le' h ht
  have hk := lkc_le (l0 lam + 1) 0
  have h1 : l0 lam + 1 ≤ 14 * xx lam := by unfold l0; omega
  have h2 : 0 + (l0 lam + 1) + 4 ≤ 15 * xx lam := by unfold l0; omega
  have h3 : (l0 lam + 1) * (0 + (l0 lam + 1) + 4) ≤ 14 * xx lam * (15 * xx lam) := Nat.mul_le_mul h1 h2
  have h4 : 4 * xx lam ≤ xx lam * xx lam := Nat.mul_le_mul_right _ hx
  unfold Bq
  have e : 2 ^ 9 * xx lam ^ 2 = 512 * (xx lam * xx lam) := by ring
  have e2 : 14 * xx lam * (15 * xx lam) = 210 * (xx lam * xx lam) := by ring
  rw [e]; rw [e2] at h3
  have : l0 lam ≤ 14 * xx lam := by omega
  omega
theorem P_le (c : ℕ) :
    2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := by
  have hx := xx_ge h
  have hc := clogNP_le h ht
  have h1 : Nat.clog 2 (NPv N lam) + 1 ≤ 16 * xx lam := by unfold l0 at hc; omega
  have h2 : (Nat.clog 2 (NPv N lam) + 1) ^ 3 ≤ (16 * xx lam) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := RqP_le' h ht c
  have h4 := Bq_le h ht
  have h5 : xx lam ^ 5 ≤ xx lam ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c
      ≤ 2 ^ 1100 * (16 * xx lam) ^ 3 * ((c + 1) * (2 ^ 9 * xx lam ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (h3.trans (Nat.mul_le_mul_left _ h4))
    _ = 2 ^ 1121 * xx lam ^ 5 * (c + 1) := by
        rw [show (2 : ℕ) ^ 1121 = 2 ^ 1100 * 2 ^ 21 by rw [← pow_add]]
        generalize (2 : ℕ) ^ 1100 = B
        ring
    _ ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
theorem budP_le (c T : ℕ) (hc : c ≤ T) : budP w N lam c ≤ 2 ^ 1121 * xx lam ^ 9 * (T + 1) :=
  (min_le_right _ _).trans ((Nat.mul_le_mul_left _ (RqP_mono N lam hc)).trans (P_le h ht T))
end rq
theorem sum_wrap (g : ℕ → ℝ) (hg0 : ∀ c, 0 ≤ g c) (M : ℕ) (hM : 0 < M) (B : ℝ)
    (hB : ∀ n, ∑ c ∈ Finset.range (n + 1), g c ≤ n * B) :
    ∀ T, ∑ j ∈ Finset.range T, g ((j + 1) % M) ≤ T * B := by
  have hBn : 0 ≤ B := by have := hB 1; simp [Finset.sum_range_succ] at this; linarith [hg0 0, hg0 1]
  have blk : ∀ n, n ≤ M → ∑ j ∈ Finset.range n, g ((j + 1) % M) ≤ n * B := by
    intro n hn
    rcases Nat.lt_or_ge n M with hlt | hge
    · rw [Finset.sum_congr rfl (fun j hj => by
          rw [Nat.mod_eq_of_lt (show j + 1 < M by have := Finset.mem_range.1 hj; omega)])]
      have e := Finset.sum_range_succ' g n
      have := hB n
      linarith [hg0 0]
    · have hn' : n = M := le_antisymm hn hge
      subst hn'
      obtain ⟨M', rfl⟩ : ∃ M', n = M' + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ, show (M' + 1) % (M' + 1) = 0 from Nat.mod_self _]
      rw [Finset.sum_congr rfl (fun j hj => by
          rw [Nat.mod_eq_of_lt (show j + 1 < M' + 1 by have := Finset.mem_range.1 hj; omega)])]
      have e := Finset.sum_range_succ' g M'
      have := hB M'
      push_cast
      linarith [hBn]
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases hT : T ≤ M
    · exact blk T hT
    · obtain ⟨T', rfl⟩ : ∃ T', T = M + T' := ⟨T - M, by omega⟩
      rw [Finset.sum_range_add]
      have e : ∑ j ∈ Finset.range T', g ((M + j + 1) % M) = ∑ j ∈ Finset.range T', g ((j + 1) % M) :=
        Finset.sum_congr rfl (fun j _ => by rw [show M + j + 1 = (j + 1) + M by ring, Nat.add_mod_right])
      rw [e]
      have h1 := blk M le_rfl
      have h2 := ih T' (by omega)
      push_cast
      linarith
theorem sum_wpow : ∀ n, ∑ i ∈ Finset.range n, (n - i) * 2 ^ i + n + 2 = 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_wpow n
    have hg := geom 0 n
    simp only [Nat.zero_add] at hg
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi => by
      rw [show n + 1 - i = (n - i) + 1 by have := Finset.mem_range.1 hi; omega, Nat.add_mul, Nat.one_mul]),
      Finset.sum_add_distrib, show n + 1 - n = 1 by omega, Nat.one_mul, pow_succ 2 (n + 1)]
    omega
theorem t4_le : ∀ t : ℕ, t + 4 ≤ 4 * 2 ^ t
  | 0 => by norm_num
  | t + 1 => by have := t4_le t; rw [pow_succ]; omega
section amort
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
def nVv (N lam : ℕ) : ℕ := 2 ^ (l0 lam + 1) + EE N lam
include h ht
theorem nVv_le : nVv N lam ≤ 3 * 2 ^ l0 lam := by
  have := E6 h ht; unfold nVv; rw [pow_succ]; omega
theorem clog_nVv : Nat.clog 2 (nVv N lam) ≤ l0 lam + 2 :=
  Nat.clog_le_of_le_pow (by have := nVv_le h ht; rw [pow_add]; omega)
omit h ht in
theorem nT_le2 (i : ℕ) : nTv N lam i ≤ 2 * (2 ^ l0 lam * 2 ^ i) := by
  have : nTv N lam i ≤ 2 ^ (l0 lam + 1 + i) := min_le_left _ _
  rw [pow_add, pow_add] at this; linarith
omit h ht in
theorem sumS1 (t : ℕ) : ∑ i ∈ Finset.range (t + 1), nTv N lam i ≤ 4 * (2 ^ l0 lam * 2 ^ t) := by
  have h1 : ∑ i ∈ Finset.range (t + 1), nTv N lam i ≤ ∑ i ∈ Finset.range (t + 1), 2 ^ (l0 lam + 1 + i) :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  have h2 := geom (l0 lam + 1) (t + 1)
  have e : 2 ^ (l0 lam + 1 + (t + 1)) = 4 * (2 ^ l0 lam * 2 ^ t) := by
    rw [show l0 lam + 1 + (t + 1) = l0 lam + t + 2 by ring, pow_add, pow_add]; ring
  rw [← e, ← h2]
  exact h1.trans (Nat.le_add_right _ _)
omit h ht in
theorem sumS3 (t : ℕ) : ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * nTv N lam i ≤ 8 * (2 ^ l0 lam * 2 ^ t) := by
  have h1 : ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * nTv N lam i ≤
      ∑ i ∈ Finset.range (t + 1), 2 * 2 ^ l0 lam * ((t + 1 - i) * 2 ^ i) :=
    Finset.sum_le_sum fun i _ => by
      have := nT_le2 (N := N) (lam := lam) i
      calc (t + 1 - i) * nTv N lam i ≤ (t + 1 - i) * (2 * (2 ^ l0 lam * 2 ^ i)) := Nat.mul_le_mul_left _ this
        _ = 2 * 2 ^ l0 lam * ((t + 1 - i) * 2 ^ i) := by ring
  rw [← Finset.mul_sum] at h1
  have h2 := sum_wpow (t + 1)
  rw [show t + 1 + 1 = t + 2 by ring] at h2
  have h3 : 2 * 2 ^ l0 lam * ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * 2 ^ i ≤ 2 * 2 ^ l0 lam * 2 ^ (t + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 2 * 2 ^ l0 lam * 2 ^ (t + 2) = 8 * (2 ^ l0 lam * 2 ^ t) := by rw [pow_add]; ring
  omega
theorem costT_le (I : IPar w) (hlv : I.lv = l0 lam + 1) (hcs : I.cSp = cSpv N lam) (t : ℕ) :
    HAmort.costT I (nTv N lam) (n2v N lam) (mS lam) (mS lam) t ≤
      (4 * (2 ^ 1003 * 3 * nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) + 4 * (2 ^ 1000 * 3 * nVv N lam) +
        18 * nVv N lam) + 2 ^ 1144 * (2 ^ l0 lam * 2 ^ t) + 2 * (6 * mS lam * (t + 1)) := by
  have hV : nV I (n2v N lam + mS lam + mS lam) = nVv N lam := by unfold nV nVv EE; rw [hlv]
  have hnV := nVv_le h ht
  have s1 := sumS1 (N := N) (lam := lam) t
  have s3 := sumS3 (N := N) (lam := lam) t
  have nt := nT_le2 (N := N) (lam := lam) t
  set u := 2 ^ l0 lam * 2 ^ t with hu
  have h4 : (t + 2) * nVv N lam ≤ 6 * u := by
    have : t + 2 ≤ 2 * 2 ^ t := by have := Nat.lt_two_pow_self (n := t); omega
    calc (t + 2) * nVv N lam ≤ (2 * 2 ^ t) * (3 * 2 ^ l0 lam) := Nat.mul_le_mul this hnV
      _ = 6 * u := by rw [hu]; ring
  have s2 : ∑ i ∈ Finset.range (t + 1), I.cSp i =
      (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (t + 1), nTv N lam i + 6 * mS lam * (t + 1) := by
    rw [hcs]; unfold cSpv
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.add_mul]
    ring
  set S1 := ∑ i ∈ Finset.range (t + 1), nTv N lam i
  set S3 := ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * nTv N lam i
  have a1 : 2 ^ 1003 * 3 * ((t + 2) * nVv N lam + S3) ≤ 2 ^ 1003 * 3 * (14 * u) :=
    Nat.mul_le_mul_left _ (by omega)
  have a2 : 2 ^ 1000 * 3 * (nVv N lam + S1) ≤ 2 ^ 1000 * 3 * nVv N lam + 2 ^ 1000 * 3 * (4 * u) := by
    rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ s1) _
  have a3 : 2 ^ 1002 * 3 * nTv N lam t ≤ 2 ^ 1002 * 3 * (2 * u) := Nat.mul_le_mul_left _ nt
  have a4 : (2 ^ 1140 + 3) * S1 ≤ (2 ^ 1140 + 3) * (4 * u) := Nat.mul_le_mul_left _ s1
  unfold HAmort.costT HAmort.qT
  rw [hV, s2]
  omega
omit ht in
theorem l0_15x : l0 lam + 3 ≤ 15 * xx lam := by have := xx_ge h; unfold l0; omega
theorem Y0_le : 4 * (2 ^ 1003 * 3 * nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) + 4 * (2 ^ 1000 * 3 * nVv N lam) +
    18 * nVv N lam ≤ 2 ^ 1014 * (xx lam * 2 ^ l0 lam) := by
  have hn := nVv_le h ht; have hc := clog_nVv h ht; have hx := l0_15x h; have x4 := xx_ge h
  have p1 : nVv N lam * (Nat.clog 2 (nVv N lam) + 1) ≤ (3 * 2 ^ l0 lam) * (15 * xx lam) :=
    Nat.mul_le_mul hn (by omega)
  have e1 : 2 ^ 1003 * 3 * nVv N lam * (Nat.clog 2 (nVv N lam) + 1) =
      2 ^ 1003 * 3 * (nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) := Nat.mul_assoc _ _ _
  have e2 : (3 * 2 ^ l0 lam) * (15 * xx lam) = 45 * (xx lam * 2 ^ l0 lam) := by ring
  have p3 : 2 ^ l0 lam ≤ xx lam * 2 ^ l0 lam := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1]; rw [e2] at p1
  have p2 : 2 ^ 1003 * 3 * (nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) ≤ 2 ^ 1003 * 3 * (45 * (xx lam * 2 ^ l0 lam)) :=
    Nat.mul_le_mul_left _ p1
  omega
theorem fA_le (I : IPar w) (hlv : I.lv = l0 lam + 1) :
    fA I (n2v N lam) (mS lam) (mS lam) ≤ 2 ^ 226 * (xx lam * 2 ^ l0 lam) := by
  have hV : nV I (n2v N lam + mS lam + mS lam) = nVv N lam := by unfold nV nVv EE; rw [hlv]
  have hE := E6 h ht; have hn := nVv_le h ht; have hc := clog_nVv h ht; have hx := l0_15x h
  have x4 := xx_ge h
  have hn2 : 6 * n2v N lam ≤ 2 ^ l0 lam := by unfold EE at hE; omega
  set M := nVv N lam + n2v N lam with hM
  have hM4 : M ≤ 4 * 2 ^ l0 lam := by omega
  have hcM : Nat.clog 2 M ≤ l0 lam + 2 := Nat.clog_le_of_le_pow (by rw [pow_add]; omega)
  have q1 : 3 * M * Nat.clog 2 M ≤ (12 * 2 ^ l0 lam) * (15 * xx lam) := Nat.mul_le_mul (by omega) (by omega)
  have q2 : 3 * nVv N lam * Nat.clog 2 (nVv N lam) ≤ (9 * 2 ^ l0 lam) * (15 * xx lam) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 10 ^ 65 * 3 * M * Nat.clog 2 M = 10 ^ 65 * (3 * M * Nat.clog 2 M) := by ring
  have e2 : 10 ^ 65 * 3 * nVv N lam * Nat.clog 2 (nVv N lam) = 10 ^ 65 * (3 * nVv N lam * Nat.clog 2 (nVv N lam)) := by
    ring
  have e3 : (12 * 2 ^ l0 lam) * (15 * xx lam) = 180 * (xx lam * 2 ^ l0 lam) := by ring
  have e4 : (9 * 2 ^ l0 lam) * (15 * xx lam) = 135 * (xx lam * 2 ^ l0 lam) := by ring
  rw [e3] at q1; rw [e4] at q2
  have r1 := Nat.mul_le_mul_left (10 ^ 65) q1
  have r2 := Nat.mul_le_mul_left (10 ^ 65) q2
  have p3 : 2 ^ l0 lam ≤ xx lam * 2 ^ l0 lam := Nat.le_mul_of_pos_left _ (by omega)
  unfold fA
  rw [hV, ← hM, e1, e2]
  omega
theorem fC_le : fC (n2v N lam) (mS lam) (mS lam) ≤ 2 ^ 223 * (xx lam * 2 ^ l0 lam) := by
  have hE := E6 h ht; have hx := l0_15x h; have x4 := xx_ge h
  have hc : Nat.clog 2 (n2v N lam + mS lam + mS lam) ≤ l0 lam := Nat.clog_le_of_le_pow (by unfold EE at hE; omega)
  have q : 3 * (n2v N lam + mS lam + mS lam) * Nat.clog 2 (n2v N lam + mS lam + mS lam) ≤ 2 ^ l0 lam * (15 * xx lam) :=
    Nat.mul_le_mul (by unfold EE at hE; omega) (by omega)
  have e1 : 10 ^ 65 * 3 * (n2v N lam + mS lam + mS lam) * Nat.clog 2 (n2v N lam + mS lam + mS lam) =
      10 ^ 65 * (3 * (n2v N lam + mS lam + mS lam) * Nat.clog 2 (n2v N lam + mS lam + mS lam)) := by ring
  have e3 : 2 ^ l0 lam * (15 * xx lam) = 15 * (xx lam * 2 ^ l0 lam) := by ring
  rw [e3] at q
  have r := Nat.mul_le_mul_left (10 ^ 65) q
  have p3 : 2 ^ l0 lam ≤ xx lam * 2 ^ l0 lam := Nat.le_mul_of_pos_left _ (by omega)
  unfold fC
  rw [e1]
  unfold EE at hE
  omega
end amort
section reb
variable {w N lam : ℕ}
noncomputable def rbR (I : IPar w) (N lam t : ℕ) : ℕ :=
  NPv N lam + (3 * EE N lam + 1) + 990 * (t + 4) + 2 * fA I (n2v N lam) (mS lam) (mS lam) +
    2 * fC (n2v N lam) (mS lam) (mS lam) + 2 * HAmort.costT I (nTv N lam) (n2v N lam) (mS lam) (mS lam) t +
    (∑ i ∈ Finset.range (t + 1), cCBv N lam i + cCBv N lam t)
def X0 (I : IPar w) (N lam : ℕ) : ℕ :=
  NPv N lam + (3 * EE N lam + 1) + 2 * fA I (n2v N lam) (mS lam) (mS lam) + 2 * fC (n2v N lam) (mS lam) (mS lam) +
    2 * (4 * (2 ^ 1003 * 3 * nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) + 4 * (2 ^ 1000 * 3 * nVv N lam) + 18 * nVv N lam)
variable (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem X0_le (I : IPar w) (hlv : I.lv = l0 lam + 1) : X0 I N lam ≤ 2 ^ 1016 * (xx lam * 2 ^ l0 lam) := by
  have a := fA_le h ht I hlv; have b := fC_le h ht; have c := Y0_le h ht
  have hE := E6 h ht; have hN := NP_le' h ht; have x4 := xx_ge h
  have p3 : 2 ^ l0 lam ≤ xx lam * 2 ^ l0 lam := Nat.le_mul_of_pos_left _ (by omega)
  rw [pow_add] at hN
  have := Nat.two_pow_pos (l0 lam)
  unfold X0; omega
theorem rbN_le (I : IPar w) (hlv : I.lv = l0 lam + 1) (hcs : I.cSp = cSpv N lam) (t : ℕ) :
    rbR I N lam t ≤ X0 I N lam + (2 ^ 1145 + 4) * (2 ^ l0 lam * 2 ^ t) +
      (∑ i ∈ Finset.range (t + 1), cCBv N lam i + cCBv N lam t) := by
  have hc := costT_le h ht I hlv hcs t
  have hx := xx_ge h
  have hl := ell_lt (lam := lam)
  have hZ : 990 + 24 * mS lam ≤ 2 ^ l0 lam := by
    have h1 : 2 ^ (xx lam + 1) * 2 ^ 11 ≤ 2 ^ l0 lam := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold l0; omega)
    unfold mS; omega
  have hm : (990 + 24 * mS lam) * (t + 4) ≤ 2 ^ l0 lam * (4 * 2 ^ t) := Nat.mul_le_mul hZ (t4_le t)
  have e1 : (990 + 24 * mS lam) * (t + 4) = 990 * (t + 4) + 4 * (6 * mS lam * (t + 4)) := by ring
  have e2 : 2 ^ l0 lam * (4 * 2 ^ t) = 4 * (2 ^ l0 lam * 2 ^ t) := by ring
  have m1 : 6 * mS lam * (t + 1) ≤ 6 * mS lam * (t + 4) := Nat.mul_le_mul_left _ (by omega)
  rw [e1, e2] at hm
  unfold rbR X0
  rw [show (2 : ℕ) ^ 1145 = 2 * 2 ^ 1144 by rw [pow_succ, Nat.mul_comm]]
  omega
omit h ht in
theorem cCBv_le (i : ℕ) :
    (cCBv N lam i : ℝ) ≤ 2 ^ 1140 * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) * nTv N lam i + 1 := by
  unfold cCBv
  have hC : (0 : ℝ) ≤ 2 ^ 1140 := pow_nonneg (by norm_num) _
  generalize (2 : ℝ) ^ 1140 = C at hC ⊢
  have hn : (0 : ℝ) ≤ nTv N lam i := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ (ell lam : ℝ) ^ 2 := sq_nonneg _
  have ha : (0 : ℝ) ≤ (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 := div_nonneg (Nat.cast_nonneg _) hl
  have h0 : (0 : ℝ) ≤ C * nTv N lam i * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg hC hn) (by linarith)
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : (Nat.clog 2 (nTv N lam i) : ℝ) ≤ (LL N : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 (min_le_right _ _)
  have h3 : (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 ≤ (LL N : ℝ) / (ell lam : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right h2 hl
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 1) (mul_nonneg hC hn)
  have e : C * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) * nTv N lam i = C * nTv N lam i * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) := by
    ring
  rw [e]; linarith
omit h ht in
theorem cCB_sum (t : ℕ) :
    ((∑ i ∈ Finset.range (t + 1), cCBv N lam i + cCBv N lam t : ℕ) : ℝ) ≤
      8 * 2 ^ 1140 * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) * (2 ^ l0 lam * 2 ^ t : ℕ) + 4 * (2 ^ l0 lam * 2 ^ t : ℕ) := by
  have s1 := sumS1 (N := N) (lam := lam) t
  have nt := nT_le2 (N := N) (lam := lam) t
  have one := cCBv_le (N := N) (lam := lam)
  set u := 2 ^ l0 lam * 2 ^ t with hu
  have hu2 : (t : ℝ) + 2 ≤ 4 * u := by
    have : t + 2 ≤ 4 * u := by
      have := t4_le t; have : 2 ^ t ≤ u := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _); omega
    exact_mod_cast this
  have s1' : ((∑ i ∈ Finset.range (t + 1), nTv N lam i : ℕ) : ℝ) ≤ 4 * u := by exact_mod_cast s1
  have nt' : (nTv N lam t : ℝ) ≤ 2 * u := by exact_mod_cast nt
  have hC : (0 : ℝ) ≤ 2 ^ 1140 := pow_nonneg (by norm_num) _
  set k : ℝ := 2 ^ 1140 * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) with hk
  have hk0 : 0 ≤ k := mul_nonneg hC (by positivity)
  have hS : (∑ i ∈ Finset.range (t + 1), (cCBv N lam i : ℝ)) ≤ k * (∑ i ∈ Finset.range (t + 1), nTv N lam i : ℕ) + (t + 1) := by
    calc (∑ i ∈ Finset.range (t + 1), (cCBv N lam i : ℝ)) ≤ ∑ i ∈ Finset.range (t + 1), (k * nTv N lam i + 1) :=
          Finset.sum_le_sum fun i _ => one i
      _ = k * (∑ i ∈ Finset.range (t + 1), nTv N lam i : ℕ) + (t + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; simp
  have e8 : 8 * 2 ^ 1140 * (1 + (LL N : ℝ) / (ell lam : ℝ) ^ 2) = 8 * k := by rw [hk]; ring
  rw [e8]
  have ht1 := one t
  have hm1 := mul_le_mul_of_nonneg_left s1' hk0
  have hm2 := mul_le_mul_of_nonneg_left nt' hk0
  have hku := mul_nonneg hk0 (Nat.cast_nonneg (α := ℝ) u)
  push_cast
  linarith
theorem rbR_le (I : IPar w) (hlv : I.lv = l0 lam + 1) (hcs : I.cSp = cSpv N lam) (t : ℕ) :
    (rbR I N lam t : ℝ) ≤ X0 I N lam + 64 * 2 ^ 1140 * (2 ^ l0 lam * 2 ^ t : ℕ) +
      8 * 2 ^ 1140 * ((LL N : ℝ) / (ell lam : ℝ) ^ 2) * (2 ^ l0 lam * 2 ^ t : ℕ) := by
  have a := rbN_le h ht I hlv hcs t
  have b := cCB_sum (N := N) (lam := lam) t
  rw [show (2 : ℕ) ^ 1145 = 2 ^ 5 * 2 ^ 1140 by rw [← pow_add]] at a
  have a' : (rbR I N lam t : ℝ) ≤ (X0 I N lam : ℝ) + (2 ^ 5 * 2 ^ 1140 + 4) * (2 ^ l0 lam * 2 ^ t : ℕ) +
      ((∑ i ∈ Finset.range (t + 1), cCBv N lam i + cCBv N lam t : ℕ) : ℝ) := by exact_mod_cast a
  have hu0 : (0 : ℝ) ≤ ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC : (1 : ℝ) ≤ 2 ^ 1140 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1140 = C at *
  generalize ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) = u at *
  have hq : (0 : ℝ) ≤ (LL N : ℝ) / (ell lam : ℝ) ^ 2 := by positivity
  nlinarith
theorem B_le (I : IPar w) (hlv : I.lv = l0 lam + 1) (hcs : I.cSp = cSpv N lam) :
    ∑ t ∈ Finset.range (KK N lam), (rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) ≤
      2 * 2 ^ 1016 * xx lam + 64 * 2 ^ 1140 * LL N + 8 * 2 ^ 1140 * ((LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2) := by
  have hX := X0_le h ht I hlv
  have hP : (0 : ℝ) < 2 ^ l0 lam := by positivity
  have hKL : (KK N lam : ℝ) ≤ LL N := by exact_mod_cast (show KK N lam ≤ LL N by unfold KK; omega)
  have hq : (0 : ℝ) ≤ (LL N : ℝ) / (ell lam : ℝ) ^ 2 := by positivity
  have hall := rbR_le h ht I hlv hcs
  have hC : (0 : ℝ) ≤ 2 ^ 1140 := pow_nonneg (by norm_num) _
  have hX' : (X0 I N lam : ℝ) / 2 ^ l0 lam ≤ 2 ^ 1016 * xx lam := by
    rw [div_le_iff₀ hP]
    have : X0 I N lam ≤ 2 ^ 1016 * xx lam * 2 ^ l0 lam := by rw [Nat.mul_assoc]; exact hX
    exact_mod_cast this
  generalize (2 : ℝ) ^ 1140 = C at hall hC ⊢
  generalize (2 : ℝ) ^ 1016 = D at hX' ⊢
  have term (t : ℕ) : (rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) ≤
      (X0 I N lam : ℝ) / 2 ^ l0 lam * (1 / 2) ^ t + (64 * C + 8 * C * ((LL N : ℝ) / (ell lam : ℝ) ^ 2)) := by
    have hu : (0 : ℝ) < ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hu]
    have := hall t
    have e1 : ((1 : ℝ) / 2) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
    have e : (X0 I N lam : ℝ) / 2 ^ l0 lam * (1 / 2) ^ t * ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) = X0 I N lam := by
      push_cast
      rw [show (X0 I N lam : ℝ) / 2 ^ l0 lam * (1 / 2) ^ t * (2 ^ l0 lam * 2 ^ t) =
          X0 I N lam * (2 ^ l0 lam / 2 ^ l0 lam) * ((1 / 2) ^ t * 2 ^ t) by ring, div_self hP.ne', e1]
      ring
    rw [add_mul, e]
    linarith
  have g := sum_geometric_two_le (KK N lam)
  have h0 : (0 : ℝ) ≤ (X0 I N lam : ℝ) / 2 ^ l0 lam := div_nonneg (Nat.cast_nonneg _) hP.le
  have h1 : (0 : ℝ) ≤ 64 * C + 8 * C * ((LL N : ℝ) / (ell lam : ℝ) ^ 2) := by
    have := mul_nonneg hC hq; linarith
  calc ∑ t ∈ Finset.range (KK N lam), (rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ)
      ≤ ∑ t ∈ Finset.range (KK N lam), ((X0 I N lam : ℝ) / 2 ^ l0 lam * (1 / 2) ^ t +
          (64 * C + 8 * C * ((LL N : ℝ) / (ell lam : ℝ) ^ 2))) := Finset.sum_le_sum fun t _ => term t
    _ = (X0 I N lam : ℝ) / 2 ^ l0 lam * ∑ t ∈ Finset.range (KK N lam), (1 / 2 : ℝ) ^ t +
          KK N lam * (64 * C + 8 * C * ((LL N : ℝ) / (ell lam : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * D * xx lam + 64 * C * LL N + 8 * C * ((LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2) := by
        have m1 := mul_le_mul_of_nonneg_left g h0
        have m2 := mul_le_mul_of_nonneg_right hKL h1
        have e : (LL N : ℝ) * (64 * C + 8 * C * ((LL N : ℝ) / (ell lam : ℝ) ^ 2)) =
            64 * C * LL N + 8 * C * ((LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2) := by ring
        linarith
omit h ht in
theorem reb_prefix (I : IPar w) (hK : 0 < KK N lam) (n : ℕ) :
    ∑ c ∈ Finset.range (n + 1),
        (if due (2 ^ l0 lam) c = true then (rbR I N lam (tj (2 ^ l0 lam) (KK N lam) c) : ℝ) else 0) ≤
      n * ∑ t ∈ Finset.range (KK N lam), (rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) := by
  have hP := Nat.two_pow_pos (l0 lam)
  have ha := HAmort.amort (2 ^ l0 lam) (KK N lam) n hP hK (rbR I N lam)
  rw [← Finset.sum_filter]
  have hc : ((∑ c ∈ (Finset.range (n + 1)).filter (fun c => due (2 ^ l0 lam) c = true),
      rbR I N lam (tj (2 ^ l0 lam) (KK N lam) c) : ℕ) : ℝ) ≤
      ((∑ t ∈ Finset.range (KK N lam), n / (2 ^ l0 lam * 2 ^ t) * rbR I N lam t : ℕ) : ℝ) := by exact_mod_cast ha
  push_cast at hc
  refine hc.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 : ((n / (2 ^ l0 lam * 2 ^ t) : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (0 : ℝ) ≤ rbR I N lam t := Nat.cast_nonneg _
  calc ((n / (2 ^ l0 lam * 2 ^ t) : ℕ) : ℝ) * (rbR I N lam t : ℝ) ≤ (n : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) * rbR I N lam t := by
        push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_right h1 h2
    _ = n * ((rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ)) := by ring
def accA (N lam : ℕ) : ℕ := 1980 + KK N lam * (1980 + 2 ^ 1140)
omit ht in
theorem total_le (T : ℕ) (hT : 1 ≤ T) (B : ℝ)
    (hB : B ≤ 2 * 2 ^ 1016 * xx lam + 64 * 2 ^ 1140 * LL N + 8 * 2 ^ 1140 * ((LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2)) :
    (accA N lam : ℝ) + T * accA N lam + T * B + 2 ^ 1121 * (xx lam : ℝ) ^ 9 * (T + 1) ≤
      2 ^ 1200 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
        (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1) := by
  have hx : (1 : ℝ) ≤ xx lam := by have := xx_ge h; exact_mod_cast (show 1 ≤ xx lam by omega)
  have hx9 : (xx lam : ℝ) ≤ (xx lam : ℝ) ^ 9 := le_self_pow₀ hx (by norm_num)
  have hKL : (KK N lam : ℝ) ≤ LL N := by exact_mod_cast (show KK N lam ≤ LL N by unfold KK; omega)
  have hK0 : (0 : ℝ) ≤ KK N lam := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2 := by positivity
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hA : (accA N lam : ℝ) = 1980 + KK N lam * (1980 + 2 ^ 1140) := by unfold accA; push_cast; ring
  have e1 : (2 : ℝ) ^ 1200 = 2 ^ 60 * 2 ^ 1140 := by rw [← pow_add]
  have e2 : (2 : ℝ) ^ 1121 ≤ 2 ^ 1140 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e3 : (2 : ℝ) ^ 1016 ≤ 2 ^ 1140 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e4 : (2048 : ℝ) ≤ 2 ^ 1140 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 11 ≤ 1140 by norm_num)
    rwa [show (2 : ℝ) ^ 11 = 2048 by norm_num] at this
  show _ ≤ 2 ^ 1200 * (T : ℝ) * ((LL N : ℝ) + (LL N : ℝ) ^ 2 / (ell lam : ℝ) ^ 2 + (xx lam : ℝ) ^ 9 + 1)
  rw [hA, e1]
  generalize (2 : ℝ) ^ 1140 = C at *
  generalize (2 : ℝ) ^ 1121 = D1 at *
  generalize (2 : ℝ) ^ 1016 = D2 at *
  have hC : (2048 : ℝ) ≤ C := e4
  clear e1
  have hL : (0 : ℝ) ≤ LL N := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ xx lam := by linarith
  set L : ℝ := (LL N : ℝ)
  set q : ℝ := L ^ 2 / (ell lam : ℝ) ^ 2
  set x9 : ℝ := (xx lam : ℝ) ^ 9
  set x : ℝ := (xx lam : ℝ)
  set t : ℝ := (T : ℝ)
  have a1 : (KK N lam : ℝ) * (1980 + C) ≤ L * (2 * C) := mul_le_mul hKL (by linarith) (by linarith) hL
  have a2 : (1 + t) * (1980 + (KK N lam : ℝ) * (1980 + C)) ≤ (2 * t) * (C + L * (2 * C)) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (by norm_num) (mul_nonneg hK0 (by linarith))) (by linarith)
  have b1 : t * B ≤ t * (2 * C * x9 + 64 * C * L + 8 * C * q) := by
    refine mul_le_mul_of_nonneg_left (hB.trans ?_) (by linarith)
    have : 2 * D2 * x ≤ 2 * C * x9 := by
      have := mul_le_mul e3 hx9 hx0 (by linarith); linarith
    linarith
  have hx90 : 0 ≤ x9 := le_trans hx0 hx9
  have c1 : D1 * x9 * (t + 1) ≤ C * x9 * (2 * t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right e2 hx90) (by linarith) (by linarith) (mul_nonneg (by linarith) hx90)
  have goal : (2 * t) * (C + L * (2 * C)) + t * (2 * C * x9 + 64 * C * L + 8 * C * q) + C * x9 * (2 * t) ≤
      2 ^ 60 * C * t * (L + q + x9 + 1) := by
    have : (2 * t) * (C + L * (2 * C)) + t * (2 * C * x9 + 64 * C * L + 8 * C * q) + C * x9 * (2 * t) =
        C * t * (68 * L + 8 * q + 4 * x9 + 2) := by ring
    rw [this]
    have hCt : 0 ≤ C * t := mul_nonneg (by linarith) (by linarith)
    have : C * t * (68 * L + 8 * q + 4 * x9 + 2) ≤ C * t * (2 ^ 60 * (L + q + x9 + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCt
    linarith
  linarith
noncomputable def gR (I : IPar w) (N lam c : ℕ) : ℝ :=
  if due (2 ^ l0 lam) c = true then (rbR I N lam (tj (2 ^ l0 lam) (KK N lam) c) : ℝ) else 0
theorem cost_main (I : IPar w) (hlv : I.lv = l0 lam + 1) (hcs : I.cSp = cSpv N lam) (M : ℕ) (hM : 0 < M)
    (T : ℕ) (hT : 1 ≤ T) :
    (accA N lam : ℝ) + ∑ j ∈ Finset.range T, ((accA N lam : ℝ) + gR I N lam ((j + 1) % M)) +
        2 ^ 1121 * (xx lam : ℝ) ^ 9 * (T + 1) ≤
      2 ^ 1200 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
        (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1) := by
  have hK := K_pos h
  set B := ∑ t ∈ Finset.range (KK N lam), (rbR I N lam t : ℝ) / ((2 ^ l0 lam * 2 ^ t : ℕ) : ℝ) with hBdef
  have hw := sum_wrap (gR I N lam) (fun c => by unfold gR; split_ifs <;> simp) M hM B
    (fun n => reb_prefix (N := N) (lam := lam) I hK n) T
  have hB := B_le h ht I hlv hcs
  have ht' := total_le h T hT B hB
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith
end reb
theorem cOff_sum {w : ℕ} (I : IPar w) : ∀ i, I.cOff i = I.zb + I.Z + ∑ j ∈ Finset.range i, (990 + I.cSp j)
  | 0 => by simp [IPar.cOff]
  | i + 1 => by rw [IPar.cOff, cOff_sum I i, Finset.sum_range_succ]; omega
section space
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h
theorem P_ell : 2 ^ l0 lam ≤ 2 ^ 11 * ell lam ^ 11 := by
  have h0 : 2 ^ xx lam ≤ ell lam := Nat.pow_log_le_self 2 (by have := ell_pos h; omega)
  have : 2 ^ l0 lam = 2 ^ 11 * (2 ^ xx lam) ^ 11 := by unfold l0; rw [← pow_mul, ← pow_add]; ring_nf
  rw [this]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 11)
theorem xP_le : xx lam * 2 ^ l0 lam ≤ 2 ^ 11 * ell lam ^ 12 := by
  have h1 : xx lam ≤ ell lam := Nat.log_le_self 2 _
  calc xx lam * 2 ^ l0 lam ≤ ell lam * (2 ^ 11 * ell lam ^ 11) := Nat.mul_le_mul h1 (P_ell h)
    _ = 2 ^ 11 * ell lam ^ 12 := by ring
theorem two_L : 2 ^ LL N ≤ 2 * N := by
  have h1 := N_gt h; have h2 := L_ge h
  have : 2 ^ LL N = 2 * 2 ^ (LL N - 1) := by rw [← pow_succ']; congr 1; omega
  omega
theorem KP_le : (KK N lam + 1) * 2 ^ l0 lam ≤ 2 * N := by
  have hK := K_pos h
  have h1 : KK N lam + 1 ≤ 2 ^ KK N lam := Nat.lt_two_pow_self
  have h2 : 2 ^ KK N lam * 2 ^ l0 lam = 2 ^ LL N := by
    rw [← pow_add]; congr 1; have := l0_le h; unfold KK; omega
  calc (KK N lam + 1) * 2 ^ l0 lam ≤ 2 ^ KK N lam * 2 ^ l0 lam := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * N := by rw [h2]; exact two_L h
theorem sumW_le' : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤ 8 * N := by
  have h1 : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤
      ∑ i ∈ Finset.range (KK N lam), 2 * 2 ^ l0 lam * ((KK N lam - i) * 2 ^ i) :=
    Finset.sum_le_sum fun i _ => by
      have := nT_le2 (N := N) (lam := lam) i
      calc (KK N lam - i) * nTv N lam i ≤ (KK N lam - i) * (2 * (2 ^ l0 lam * 2 ^ i)) := Nat.mul_le_mul_left _ this
        _ = 2 * 2 ^ l0 lam * ((KK N lam - i) * 2 ^ i) := by ring
  rw [← Finset.mul_sum] at h1
  have h2 := sum_wpow (KK N lam)
  have h3 : 2 * 2 ^ l0 lam * ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * 2 ^ i ≤ 2 * 2 ^ l0 lam * 2 ^ (KK N lam + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : 2 * 2 ^ l0 lam * 2 ^ (KK N lam + 1) = 4 * 2 ^ LL N := by
    rw [show LL N = KK N lam + l0 lam by have := l0_le h; unfold KK; omega, pow_add, pow_succ]; ring
  have := two_L h
  omega
include ht
theorem top_le : (hJ hX hC h).cOff (KK N lam) ≤ 2 ^ 1200 * (N + Nat.log 2 lam ^ 12) := by
  rw [cOff_sum]
  show 2 ^ 1100 * (NPv N lam + 1) + 990 + zsz (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) +
      ∑ j ∈ Finset.range (KK N lam), (990 + cSpv N lam j) ≤ 2 ^ 1200 * (N + ell lam ^ 12)
  have hE := E6 h ht; have hNP := NP_le' h ht; have hn := nVv_le h ht; have hc := clog_nVv h ht
  have hx := l0_15x h; have x4 := xx_ge h; have hxP := xP_le h; have hKP := KP_le h
  have hW := sumW_le' h; have hS := sum_nT h; have hP1 := Nat.two_pow_pos (l0 lam)
  have hV : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = nVv N lam := rfl
  have hKb : (bI hX hC h).K = KK N lam := rfl
  have hp3 : 2 ^ l0 lam ≤ xx lam * 2 ^ l0 lam := Nat.le_mul_of_pos_left _ (by omega)
  have p1 : nVv N lam * (Nat.clog 2 (nVv N lam) + 1) ≤ (3 * 2 ^ l0 lam) * (15 * xx lam) := Nat.mul_le_mul hn (by omega)
  have e1 : (3 * 2 ^ l0 lam) * (15 * xx lam) = 45 * (xx lam * 2 ^ l0 lam) := by ring
  have e2 : 2 ^ 1003 * 3 * nVv N lam * (Nat.clog 2 (nVv N lam) + 1) =
      2 ^ 1003 * 3 * (nVv N lam * (Nat.clog 2 (nVv N lam) + 1)) := Nat.mul_assoc _ _ _
  rw [e1] at p1
  have p1' := Nat.mul_le_mul_left (2 ^ 1003 * 3) p1
  have p2 : (KK N lam + 1) * nVv N lam ≤ (KK N lam + 1) * (3 * 2 ^ l0 lam) := Nat.mul_le_mul_left _ hn
  have e3 : (KK N lam + 1) * (3 * 2 ^ l0 lam) = 3 * ((KK N lam + 1) * 2 ^ l0 lam) := by ring
  rw [e3] at p2
  have hcs : ∑ j ∈ Finset.range (KK N lam), (990 + cSpv N lam j) =
      990 * KK N lam + (2 ^ 1140 + 3) * ∑ j ∈ Finset.range (KK N lam), nTv N lam j + 6 * mS lam * KK N lam := by
    unfold cSpv
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, smul_eq_mul, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.add_mul]
    ring
  have hmK : 6 * mS lam * KK N lam ≤ 3 * EE N lam := by
    unfold EE n2v
    have : 6 * mS lam * KK N lam = 3 * (KK N lam * (mS lam + mS lam)) := by ring
    omega
  have hKN : KK N lam ≤ 2 * N := by
    have := KP_le h; have : KK N lam ≤ (KK N lam + 1) * 2 ^ l0 lam := by nlinarith
    omega
  have hS' : (2 ^ 1140 + 3) * ∑ j ∈ Finset.range (KK N lam), nTv N lam j ≤ (2 ^ 1140 + 3) * (3 * N) :=
    Nat.mul_le_mul_left _ hS
  have hl12 : 2 ^ 1100 * (NPv N lam + 1) ≤ 2 ^ 1100 * (2 ^ 5 * 2 ^ l0 lam + 1) := by
    rw [pow_add] at hNP; exact Nat.mul_le_mul_left _ (by omega)
  have hl12' : 2 ^ 1100 * (2 ^ 5 * 2 ^ l0 lam + 1) ≤ 2 ^ 1106 * (xx lam * 2 ^ l0 lam) := by
    have : 2 ^ 5 * 2 ^ l0 lam + 1 ≤ 2 ^ 6 * (xx lam * 2 ^ l0 lam) := by omega
    calc 2 ^ 1100 * (2 ^ 5 * 2 ^ l0 lam + 1) ≤ 2 ^ 1100 * (2 ^ 6 * (xx lam * 2 ^ l0 lam)) := Nat.mul_le_mul_left _ this
      _ = 2 ^ 1106 * (xx lam * 2 ^ l0 lam) := by rw [← Nat.mul_assoc, ← pow_add]
  have hfin : 2 ^ 1200 * (N + ell lam ^ 12) = 2 ^ 1200 * N + 2 ^ 1189 * (2 ^ 11 * ell lam ^ 12) := by
    rw [Nat.mul_add, show (2 : ℕ) ^ 1200 = 2 ^ 1189 * 2 ^ 11 by rw [← pow_add], Nat.mul_assoc, Nat.mul_assoc]
  unfold zsz qS nBA
  rw [hV, hKb, e2, hcs, hfin]
  have := Nat.mul_le_mul_left (2 ^ 1189) hxP
  have hn' : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 3 * 2 ^ l0 lam := hV ▸ hn
  have hy : (bI hX hC h).nX = NPv N lam := rfl
  have hEE : EE N lam = n2v N lam + mS lam + mS lam := rfl
  omega
end space
end Headline.HCost
end
section
set_option autoImplicit false
namespace Headline.HObs
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall Headline.Access PerfORAM.EmbedR
variable {w : ℕ}
structure Ob where
  ph : ℕ
  lx : ℕ
  lv : ℕ
  ctr : ℕ
  gc : ℕ
  pg : ℕ
  ix : ℕ
  jv : ℕ
  dd : ℕ
def pgOf (r : Regs w 1021) : ℕ := (r pgHi).val * 2 ^ w + (r pgLo).val
def ob (r : Regs w 1021) : Ob :=
  ⟨phOf r, lxOf r, lvOf r, ctrOf r, gcnt r, pgOf r, idx r, (r iJ).val, (r deadR).val⟩
def IsObs (i : Fin (1021 + 3)) : Prop :=
  i = phR ∨ i = lxR ∨ i = lvR ∨ i = ctLo ∨ i = ctHi ∨ i = pgLo ∨ i = pgHi ∨ i = gLo ∨ i = gHi ∨
    i = deadR ∨ i = iGh ∨ i = iJ ∨ i = iG
instance instDecidableIsObs (i : Fin (1021 + 3)) : Decidable (IsObs i) := by unfold IsObs; infer_instance
theorem obs_ge {i : Fin (1021 + 3)} (h : IsObs i) : 993 ≤ i.val := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem ob_congr {r r' : Regs w 1021} (h : ∀ i, IsObs i → r' i = r i) : ob r' = ob r := by
  simp only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx]
  rw [h phR (by simp [IsObs]), h lxR (by simp [IsObs]), h lvR (by simp [IsObs]), h ctLo (by simp [IsObs]),
    h ctHi (by simp [IsObs]), h gLo (by simp [IsObs]), h gHi (by simp [IsObs]), h pgLo (by simp [IsObs]),
    h pgHi (by simp [IsObs]), h iGh (by simp [IsObs]), h iG (by simp [IsObs]), h iJ (by simp [IsObs]),
    h deadR (by simp [IsObs])]
theorem ob_hi {r r' : Regs w 1021} (h : ∀ i : Fin (1021 + 3), 993 ≤ i.val → r' i = r i) : ob r' = ob r :=
  ob_congr fun i hi => h i (obs_ge hi)
theorem ob_upd (r : Regs w 1021) (X : Fin (1021 + 3)) (v : Word w) (hX : ¬ IsObs X) :
    ob (Function.update r X v) = ob r :=
  ob_congr fun i hi => Function.update_of_ne (fun e => hX (by rw [← e]; exact hi)) _ _
theorem ob_updlo (r : Regs w 1021) (X : Fin (1021 + 3)) (v : Word w) (hX : X.val < 993) :
    ob (Function.update r X v) = ob r :=
  ob_upd r X v fun h => by have := obs_ge h; omega
theorem ob_ext {K : ℕ} (hK : K ≤ 990) (r : Regs w 1021) (x : Regs w K) : ob (ext r x) = ob r :=
  ob_hi fun i hi => ext_hi r x i (by omega)
theorem ob_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : ob (setIn r x) = ob r :=
  ob_hi fun i hi => by simp only [setIn]; rw [dif_neg (by omega)]
theorem ob_setDS (r : Regs w 1021) (s : DS w) : ob (setDS r s) = ob r :=
  ob_hi fun i hi => setDS_out r s i (Or.inr (by omega))
theorem ob_setPc (r : Regs w 1021) (k : ℕ) : ob (setPc r k) = ob r := ob_upd _ _ _ (by decide)
theorem ob_setMd (r : Regs w 1021) (k : ℕ) : ob (setMd r k) = ob r := ob_upd _ _ _ (by decide)
theorem ofv {k : ℕ} (hk : k < 2 ^ w) : (Word.ofNat w k).val = k := Nat.mod_eq_of_lt hk
theorem ob_setPh (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : ob (setPh r k) = { ob r with ph := k } := by
  simp only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setPh, Function.update_self, ofv hk]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem ob_setLx (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : ob (setLx r k) = { ob r with lx := k } := by
  simp only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setLx, Function.update_self, ofv hk]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem ob_setLv (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : ob (setLv r k) = { ob r with lv := k } := by
  simp only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setLv, Function.update_self, ofv hk]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem two_word (x : ℕ) :
    (x / 2 ^ w % 2 ^ w) * 2 ^ w + x % 2 ^ w = x % (2 ^ w * 2 ^ w) := by
  rw [Nat.mod_mul]; ring
theorem ob_setCtr (r : Regs w 1021) (x : ℕ) :
    ob (setCtr r x) = { ob r with ctr := x % (2 ^ w * 2 ^ w) } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setCtr,
    Function.update_apply, ite_true, ite_false, Ob.mk.injEq]
  simp only [Word.ofNat, true_and, and_true]; exact two_word x
theorem ob_setG (r : Regs w 1021) {x : ℕ} (hx : x < 2 ^ w * 2 ^ w) :
    ob (setG r x) = { ob r with gc := x } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setG,
    Function.update_apply, ite_true, ite_false, Ob.mk.injEq]
  simp only [Word.ofNat, true_and, and_true]; rw [two_word x]; exact Nat.mod_eq_of_lt hx
theorem ob_saveG (r : Regs w 1021) : ob (saveG r) = { ob r with pg := (ob r).gc } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, saveG,
    Function.update_apply, ite_true, ite_false]
theorem ob_restoreG (r : Regs w 1021) : ob (restoreG r) = { ob r with gc := (ob r).pg } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, restoreG,
    Function.update_apply, ite_true, ite_false]
theorem ob_setDead (r : Regs w 1021) (hw : 1 ≤ w) : ob (setDead r) = { ob r with dd := 1 } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setDead,
    Function.update_apply, ite_true, ite_false, Ob.mk.injEq]
  simp only [true_and]; exact ofv (Nat.one_lt_two_pow (by omega))
theorem ob_setJ (r : Regs w 1021) (v : Word w) : ob (Function.update r iJ v) = { ob r with jv := v.val } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx,
    Function.update_apply, ite_true, ite_false]
theorem ob_setR (r : Regs w 1021) (v : Word w) : ob (Function.update r iR v) = ob r := ob_upd _ _ _ (by decide)
theorem ob_vReg (r : Regs w 1021) {j : ℕ} (hj : j < 512) (v : Word w) :
    ob (Function.update r (vReg j) v) = ob r := ob_updlo _ _ _ (by rw [vReg_val (by omega)]; omega)
theorem ob_wI (r : Regs w 1021) {j : ℕ} (hj : j < 990) (v : Word w) :
    ob (Function.update r (wI j) v) = ob r := ob_updlo _ _ _ (by rw [wI_val hj]; omega)
theorem ob_setIdx (r : Regs w 1021) {n : ℕ} (hn : n < 2 ^ w * 2 ^ w) :
    ob (setIdx r n) = { ob r with ix := n } := by
  simp (config := {decide := true}) only [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, setIdx,
    Function.update_apply, ite_true, ite_false, Ob.mk.injEq]
  simp only [Word.ofNat, true_and, and_true]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem ob_cpre (r : Regs w 1021) : ob (CPhase.cpre r) = { ob r with ix := 0, jv := 0 } := by
  rw [CPhase.cpre, ob_setIdx _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)), ob_setJ, ob_setR]
  rfl
theorem ob_advance (r : Regs w 1021) (hn : idx r + 1 < 2 ^ w * 2 ^ w) :
    ob (advance r) = { ob r with ix := idx r + 1, jv := 0 } := by
  have e : ∀ i, IsObs i → i ≠ iJ → advance r i = setIdx r (idx r + 1) i := fun i hi hJ => by
    simp only [advance]; rw [if_neg]
    rintro (h | h | h)
    · have := obs_ge hi; omega
    · subst h; revert hi; decide
    · exact hJ h
  have h1 : ob (advance r) = { ob (setIdx r (idx r + 1)) with jv := 0 } := by
    have := ob_congr (r := Function.update (setIdx r (idx r + 1)) iJ (Word.zero w)) (r' := advance r)
      (fun i hi => by
        by_cases hJ : i = iJ
        · subst hJ; simp only [advance, Function.update_self]; exact if_pos (show Scratch iJ from Or.inr (Or.inr rfl))
        · rw [e i hi hJ, Function.update_of_ne hJ])
    rw [this, ob_setJ]; rfl
  rw [h1, ob_setIdx _ hn]
theorem ob_ansL (r : Regs w 1021) : ob (ansL r) = ob r := by
  unfold ansL
  split_ifs
  · rfl
  · rw [ob_upd _ _ _ (by decide), ob_upd _ _ _ (by decide)]
  · rw [ob_upd _ _ _ (by decide), ob_upd _ _ _ (by decide)]
  · rfl
def mk (r : Regs w 1021) : Bool := decide ((r 1).val = 2 ^ w - 1)
end Headline.HObs
end
section
set_option autoImplicit false
namespace Headline.Pot
open OblivRAM OblivRAMLib OblivRAMLib.Machine
variable {w K : ℕ}
def StepOK (M : Machine w K) (Φ g : Regs w K → ℕ) (Inv : Regs w K → Prop) (S : ℕ) : Prop :=
  ∀ r, Inv r →
    match M.step r with
    | .read a nx => a < S ∧ ∀ v, Inv (nx v) ∧ 1 + Φ (nx v) + g r ≤ Φ r + g (nx v)
    | .write a _ nx => a < S ∧ Inv nx ∧ 1 + Φ nx + g r ≤ Φ r + g nx
    | .sample _ _ nx => ∀ i, Inv (nx i) ∧ Φ (nx i) + g r ≤ Φ r + g (nx i)
    | .query _ nx => ∀ v, Inv (nx v) ∧ Φ (nx v) + g r ≤ Φ r + g (nx v)
    | .halt => True
variable (M : Machine w K) (Φ g : Regs w K → ℕ) (Inv : Regs w K → Prop) (S : ℕ) (O : Oracle w)
theorem run_pot (hS : StepOK M Φ g Inv S) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (tr : Trace), Inv r →
      some (r', m', tr) ∈ (M.run O f r m).support →
      Inv r' ∧ tr.length + Φ r' + g r ≤ Φ r + g r' ∧ ∀ e ∈ tr, e.2 < S := by
  intro f
  induction f with
  | zero => intro r m r' m' tr _ h; simp [run_zero] at h
  | succ f ih =>
    intro r m r' m' tr hI h
    have hs := hS r hI
    cases hst : M.step r with
    | halt =>
      rw [run_succ_halt M O f r m hst] at h
      simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [hI]
    | read a nx =>
      rw [hst] at hs
      rw [run_succ_read M O f r m hst, PMF.support_map] at h
      obtain ⟨x, hx, hxe⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hxe
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl, rfl⟩ := hxe
        obtain ⟨hI1, hp1⟩ := hs.2 (m a)
        obtain ⟨hI', hp, ha⟩ := ih _ _ _ _ _ hI1 hx
        refine ⟨hI', ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact hs.1
          · exact ha e he
    | write a v nx =>
      rw [hst] at hs
      rw [run_succ_write M O f r m hst, PMF.support_map] at h
      obtain ⟨x, hx, hxe⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hxe
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl, rfl⟩ := hxe
        obtain ⟨ha0, hI1, hp1⟩ := hs
        obtain ⟨hI', hp, ha⟩ := ih _ _ _ _ _ hI1 hx
        refine ⟨hI', ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact ha0
          · exact ha e he
    | sample k hk nx =>
      rw [hst] at hs
      rw [run_succ_sample M O f r m hst, PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hx⟩ := h
      obtain ⟨hI1, hp1⟩ := hs i
      obtain ⟨hI', hp, ha⟩ := ih _ _ _ _ _ hI1 hx
      exact ⟨hI', by omega, ha⟩
    | query x nx =>
      rw [hst] at hs
      rw [run_succ_query M O f r m hst] at h
      obtain ⟨hI1, hp1⟩ := hs (O x)
      obtain ⟨hI', hp, ha⟩ := ih _ _ _ _ _ hI1 h
      exact ⟨hI', by omega, ha⟩
end Headline.Pot
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Headline.HStep
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall Headline.Access Headline.Rebuild Headline.XLoop Headline.BCall PerfORAM.EmbedR Headline.HObs
variable {w : ℕ}
abbrev MM (w : ℕ) : ℕ := 2 ^ w * 2 ^ w
def prog (cc : Circ w) (i j : ℕ) : ℕ :=
  match gateAt cc i with
  | some g => if j ≤ g.k then j else j - 1
  | none => 0
def remC (cc : Circ w) (i j : ℕ) : ℕ := 2 * OblivCircuit.Circuit.cost (cc.drop i) - prog cc i j
def JOk (cc : Circ w) (i j : ℕ) : Prop := ∀ g, gateAt cc i = some g → j ≤ 2 * g.k + 1
theorem drop_gate {cc : Circ w} {i : ℕ} {g : G w} (h : gateAt cc i = some g) :
    cc.drop i = g :: cc.drop (i + 1) := by
  unfold gateAt at h
  rcases e : cc.drop i with _ | ⟨g', t⟩
  · rw [e] at h; simp at h
  · rw [e] at h; simp only [List.head?_cons, Option.some.injEq] at h; subst h
    congr 1
    rw [← List.drop_drop, e]; rfl
theorem cost_drop {cc : Circ w} {i : ℕ} {g : G w} (h : gateAt cc i = some g) :
    OblivCircuit.Circuit.cost (cc.drop i) = g.k + OblivCircuit.Circuit.cost (cc.drop (i + 1)) := by
  rw [drop_gate h]; simp [OblivCircuit.Circuit.cost]
theorem idx_lt_len {cc : Circ w} {i : ℕ} {g : G w} (h : gateAt cc i = some g) : i < cc.length := by
  unfold gateAt at h
  by_contra hc
  rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
theorem gate_mem {cc : Circ w} {i : ℕ} {g : G w} (h : gateAt cc i = some g) : g ∈ cc := by
  have := drop_gate h
  exact List.mem_of_mem_drop (this ▸ List.mem_cons_self)
theorem prog_zero (cc : Circ w) (i : ℕ) : prog cc i 0 = 0 := by
  unfold prog; split <;> simp
section rem
variable {cc : Circ w} {i j : ℕ} {g : G w} (hg : gateAt cc i = some g)
include hg
theorem rem_eq (j : ℕ) : remC cc i j = 2 * (g.k + OblivCircuit.Circuit.cost (cc.drop (i + 1))) -
    (if j ≤ g.k then j else j - 1) := by
  unfold remC prog; rw [cost_drop hg, hg]
theorem rem_rd (hj : j < g.k) : 1 + remC cc i (j + 1) = remC cc i j := by
  rw [rem_eq hg, rem_eq hg, if_pos (by omega), if_pos (by omega)]; omega
theorem rem_dr (hj : j = g.k) : remC cc i (j + 1) = remC cc i j := by
  rw [rem_eq hg, rem_eq hg, if_neg (by omega), if_pos (by omega)]; omega
theorem rem_wr (h1 : g.k < j) (h2 : j < 2 * g.k + 1) : 1 + remC cc i (j + 1) = remC cc i j := by
  rw [rem_eq hg, rem_eq hg, if_neg (by omega), if_neg (by omega)]; omega
theorem rem_adv (hj : j = 2 * g.k + 1) : remC cc (i + 1) 0 = remC cc i j := by
  rw [rem_eq hg, if_neg (by omega)]
  unfold remC; rw [prog_zero]; omega
end rem
section pot
variable (a : APar w) (p : RPar w) (CL : ℕ)
def Xs (c j : ℕ) : ℕ := ∑ i ∈ Finset.Ico j a.L, if p.xl c i = true then 990 + p.cCE i else 0
def R26 (c : ℕ) : ℕ := 990 + (p.nB c + 1)
def R24 (c : ℕ) : ℕ := 2 * OblivCircuit.Circuit.cost (p.cC c) + R26 p c
def R21 (c : ℕ) : ℕ := p.cCB (p.tj c) + 990 + R24 p c
def R19 (c : ℕ) : ℕ := 2 * OblivCircuit.Circuit.cost (p.cB c) + R21 p c
def R14 (c : ℕ) : ℕ := 2 * OblivCircuit.Circuit.cost (p.cA c) + Xs a p c 0 + R19 p c
def R10 (c : ℕ) : ℕ := p.nX + (990 + R14 a p c)
def Rb (c : ℕ) : ℕ := if a.due c = true then R10 a p c else 0
def Wl : ℕ := 1980 + CL
def phi (o : Ob) : ℕ :=
  match o.ph with
  | 0 => 1980 + a.L * Wl CL + Rb a p ((o.ctr + 1) % MM w)
  | 1 => 1980 + a.L * Wl CL + Rb a p ((o.ctr + 1) % MM w)
  | 2 => (990 - o.lx) + 990 + a.L * Wl CL + Rb a p ((o.ctr + 1) % MM w)
  | 3 => (a.L - o.lv) * Wl CL + 990 + Rb a p ((o.ctr + 1) % MM w)
  | 4 => (990 - o.lx) + CL + 990 + (a.L - o.lv - 1) * Wl CL + 990 + Rb a p ((o.ctr + 1) % MM w)
  | 5 => (CL - o.gc) + 990 + (a.L - o.lv - 1) * Wl CL + 990 + Rb a p ((o.ctr + 1) % MM w)
  | 6 => (990 - o.lx) + (a.L - o.lv - 1) * Wl CL + 990 + Rb a p ((o.ctr + 1) % MM w)
  | 7 => (990 - o.lx) + Rb a p ((o.ctr + 1) % MM w)
  | 8 => Rb a p ((o.ctr + 1) % MM w)
  | 9 => Rb a p o.ctr
  | 10 => R10 a p o.ctr
  | 11 => 0
  | 12 => (p.nX - o.lx) + (990 + R14 a p o.ctr)
  | 13 => (990 - o.lx) + R14 a p o.ctr
  | 14 => R14 a p o.ctr
  | 15 => remC (p.cA o.ctr) o.ix o.jv + Xs a p o.ctr 0 + R19 p o.ctr
  | 16 => Xs a p o.ctr o.lv + R19 p o.ctr
  | 17 => (990 - o.lx) + p.cCE o.lv + Xs a p o.ctr (o.lv + 1) + R19 p o.ctr
  | 18 => (p.cCE o.lv - o.gc) + Xs a p o.ctr (o.lv + 1) + R19 p o.ctr
  | 19 => R19 p o.ctr
  | 20 => remC (p.cB o.ctr) o.ix o.jv + R21 p o.ctr
  | 21 => R21 p o.ctr
  | 22 => (p.cCB (p.tj o.ctr) - o.gc) + 990 + R24 p o.ctr
  | 23 => (990 - o.lx) + R24 p o.ctr
  | 24 => R24 p o.ctr
  | 25 => remC (p.cC o.ctr) o.ix o.jv + R26 p o.ctr
  | 26 => (990 - o.lx) + (p.nB o.ctr + 1)
  | 27 => p.nB o.ctr + 1 - o.lx
  | _ => 0
def Φo (o : Ob) (m : Bool) : ℕ := if o.dd ≠ 0 ∨ (o.ph = 0 ∧ m = true) then 0 else phi a p CL o
def Park (k : ℕ) : Prop := (3 ≤ k ∧ k ≤ 7) ∨ (14 ≤ k ∧ k ≤ 26)
instance instDecidablePark (k : ℕ) : Decidable (Park k) := by unfold Park; infer_instance
def go (o : Ob) : ℕ := if Park o.ph then o.pg else o.gc
def Pre (o : Ob) (m : Bool) : Prop := (o.ph = 0 ∧ m = false) ∨ (1 ≤ o.ph ∧ o.ph ≤ 8)
instance instDecidablePre (o : Ob) (m : Bool) : Decidable (Pre o m) := by unfold Pre; infer_instance
def Live (k : ℕ) (o : Ob) (m : Bool) : Prop :=
  o.ph ≤ 27 ∧ (if Pre o m then o.ctr = (k - 1) % MM w else o.ctr = k % MM w) ∧
    ((o.ph = 4 ∨ o.ph = 5 ∨ o.ph = 6 ∨ o.ph = 17 ∨ o.ph = 18) → o.lv < a.L) ∧
    (o.ph = 15 → JOk (p.cA o.ctr) o.ix o.jv) ∧ (o.ph = 20 → JOk (p.cB o.ctr) o.ix o.jv) ∧
    (o.ph = 25 → JOk (p.cC o.ctr) o.ix o.jv)
def Invo (B : ℕ → ℕ) (k : ℕ) (o : Ob) (m : Bool) : Prop := go o ≤ B k ∧ (o.dd ≠ 0 ∨ Live a p k o m)
def Φ (r : Regs w 1021) : ℕ := Φo a p CL (ob r) (mk r)
def g (r : Regs w 1021) : ℕ := go (ob r)
def Inv (B : ℕ → ℕ) (k : ℕ) (r : Regs w 1021) : Prop := Invo a p B k (ob r) (mk r)
end pot
section ops
variable (Φ' g' : Regs w 1021 → ℕ) (Inv' : Regs w 1021 → Prop) (S : ℕ)
def OpOK (r : Regs w 1021) : Op w 1021 → Prop
  | .read x nx => x < S ∧ ∀ v, Inv' (nx v) ∧ 1 + Φ' (nx v) + g' r ≤ Φ' r + g' (nx v)
  | .write x _ nx => x < S ∧ Inv' nx ∧ 1 + Φ' nx + g' r ≤ Φ' r + g' nx
  | .sample _ _ nx => ∀ i, Inv' (nx i) ∧ Φ' (nx i) + g' r ≤ Φ' r + g' (nx i)
  | .query _ nx => ∀ v, Inv' (nx v) ∧ Φ' (nx v) + g' r ≤ Φ' r + g' (nx v)
  | .halt => True
theorem stepOK_of (M : Machine w 1021) (h : ∀ r, Inv' r → OpOK Φ' g' Inv' S r (M.step r)) :
    Pot.StepOK M Φ' g' Inv' S := by
  intro r hr
  have := h r hr
  revert this
  cases M.step r <;> exact id
end ops
section gen
variable (a : APar w) (p : RPar w) (CL : ℕ) (B : ℕ → ℕ) (k S : ℕ)
def Tr (o o' : Ob) (e : ℕ) : Prop :=
  Invo a p B k o' false ∧ e + Φo a p CL o' false + go o ≤ Φo a p CL o false + go o'
abbrev OK (r : Regs w 1021) (op : Op w 1021) : Prop :=
  OpOK (Φ a p CL) g (Inv a p B k) S r op
variable {a p CL B k S}
theorem Φo_m {o : Ob} (h : o.ph ≠ 0) (m m' : Bool) : Φo a p CL o m = Φo a p CL o m' := by
  unfold Φo; simp [h]
theorem Invo_m {o : Ob} (h : o.ph ≠ 0) (m m' : Bool) : Invo a p B k o m ↔ Invo a p B k o m' := by
  unfold Invo Live Pre; simp [h]
theorem Φ_eq {r : Regs w 1021} (h : (ob r).ph ≠ 0) : Φ a p CL r = Φo a p CL (ob r) false :=
  Φo_m h _ _
theorem Inv_iff {r : Regs w 1021} (h : (ob r).ph ≠ 0) : Inv a p B k r ↔ Invo a p B k (ob r) false :=
  Invo_m h _ _
theorem Tr.mono {o o' : Ob} {e e' : ℕ} (h : Tr a p CL B k o o' e') (he : e ≤ e') : Tr a p CL B k o o' e :=
  ⟨h.1, by have := h.2; omega⟩
theorem ok_sample {r r' : Regs w 1021} (hph : (ob r).ph ≠ 0) (hph' : (ob r').ph ≠ 0)
    (h : Tr a p CL B k (ob r) (ob r') 0) (n : ℕ) (hn : 0 < n) :
    OK a p CL B k S r (.sample n hn (fun _ => r')) := by
  intro _
  dsimp only
  refine ⟨(Inv_iff hph').2 h.1, ?_⟩
  rw [Φ_eq hph, Φ_eq hph']; have := h.2; unfold g; omega
theorem ok_sampleF {r : Regs w 1021} {n : ℕ} (hn : 0 < n) (nx : Fin n → Regs w 1021)
    (hph : (ob r).ph ≠ 0) (he : ∀ i, ob (nx i) = ob r) (hI : Invo a p B k (ob r) false) :
    OK a p CL B k S r (.sample n hn nx) := by
  intro i
  have hph' : (ob (nx i)).ph ≠ 0 := by rw [he]; exact hph
  refine ⟨(Inv_iff hph').2 (by rw [he]; exact hI), ?_⟩
  rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [he]
theorem ok_queryF {r : Regs w 1021} (x : Fin 3 → Word w) (nx : Word w → Regs w 1021)
    (hph : (ob r).ph ≠ 0) (he : ∀ i, ob (nx i) = ob r) (hI : Invo a p B k (ob r) false) :
    OK a p CL B k S r (.query x nx) := by
  intro i
  have hph' : (ob (nx i)).ph ≠ 0 := by rw [he]; exact hph
  refine ⟨(Inv_iff hph').2 (by rw [he]; exact hI), ?_⟩
  rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [he]
theorem ok_skip {r r' : Regs w 1021} (hph : (ob r).ph ≠ 0) (hph' : (ob r').ph ≠ 0)
    (h : Tr a p CL B k (ob r) (ob r') 0) : OK a p CL B k S r (skipOp r') :=
  ok_sample hph hph' h 1 Nat.one_pos
theorem tr_same {o : Ob} (hI : Invo a p B k o false) : Tr a p CL B k o o 0 := ⟨hI, by omega⟩
theorem ok_dead {r : Regs w 1021} (hw : 1 ≤ w) (hph : (ob r).ph ≠ 0) (hI : Invo a p B k (ob r) false) :
    OK a p CL B k S r (deadOp r) := by
  intro _
  have e := ob_setDead r hw
  have hph' : (ob (setDead r)).ph ≠ 0 := by rw [e]; exact hph
  refine ⟨(Inv_iff hph').2 ?_, ?_⟩
  · rw [e]; exact ⟨hI.1, Or.inl (by simp)⟩
  · rw [Φ_eq hph', e]; unfold g; rw [e]; simp [Φo, go]
variable (hw : 1024 < 2 ^ w)
include hw
theorem ok_ld {r : Regs w 1021} (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021) (hph : (ob r).ph ≠ 0)
    (hs : sb + 990 ≤ S) (h1 : (ob r).lx < 990 → Tr a p CL B k (ob r) { ob r with lx := (ob r).lx + 1 } 1)
    (h2 : ¬ (ob r).lx < 990 → (ob (nxt r)).ph ≠ 0 ∧ Tr a p CL B k (ob r) (ob (nxt r)) 0) :
    OK a p CL B k S r (ldOp sb nxt r) := by
  unfold ldOp
  split_ifs with hl
  · refine ⟨by show sb + lxOf r < S; have : lxOf r < 990 := hl; omega, fun v => ?_⟩
    have e : ob (setLx (Function.update r (wI (lxOf r)) v) (lxOf r + 1)) = { ob r with lx := (ob r).lx + 1 } := by
      rw [ob_setLx _ (by omega), ob_wI _ hl]; rfl
    have hph' : (ob (setLx (Function.update r (wI (lxOf r)) v) (lxOf r + 1))).ph ≠ 0 := by rw [e]; exact hph
    have ht := h1 hl
    refine ⟨(Inv_iff hph').2 (by rw [e]; exact ht.1), ?_⟩
    rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e]; exact ht.2
  · obtain ⟨hp, ht⟩ := h2 hl
    exact ok_sample hph hp ht 1 Nat.one_pos
theorem ok_sv {r : Regs w 1021} (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021) (hph : (ob r).ph ≠ 0)
    (hs : sb + 990 ≤ S) (h1 : (ob r).lx < 990 → Tr a p CL B k (ob r) { ob r with lx := (ob r).lx + 1 } 1)
    (h2 : ¬ (ob r).lx < 990 → (ob (nxt r)).ph ≠ 0 ∧ Tr a p CL B k (ob r) (ob (nxt r)) 0) :
    OK a p CL B k S r (svOp sb nxt r) := by
  unfold svOp
  split_ifs with hl
  · refine ⟨by show sb + lxOf r < S; have : lxOf r < 990 := hl; omega, ?_⟩
    have e : ob (setLx r (lxOf r + 1)) = { ob r with lx := (ob r).lx + 1 } := ob_setLx _ (by omega)
    have hph' : (ob (setLx r (lxOf r + 1))).ph ≠ 0 := by rw [e]; exact hph
    have ht := h1 hl
    refine ⟨(Inv_iff hph').2 (by rw [e]; exact ht.1), ?_⟩
    rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e]; exact ht.2
  · obtain ⟨hp, ht⟩ := h2 hl
    exact ok_sample hph hp ht 1 Nat.one_pos
theorem ok_z {r : Regs w 1021} (nxt : Regs w 1021 → Regs w 1021) (hph : (ob r).ph ≠ 0)
    (h1 : (ob r).lx < 990 → Tr a p CL B k (ob r) { ob r with lx := (ob r).lx + 1 } 0)
    (h2 : ¬ (ob r).lx < 990 → (ob (nxt r)).ph ≠ 0 ∧ Tr a p CL B k (ob r) (ob (nxt r)) 0) :
    OK a p CL B k S r (zOp nxt r) := by
  unfold zOp
  split_ifs with hl
  · have e : ob (setLx (Function.update r (wI (lxOf r)) (Word.zero w)) (lxOf r + 1)) =
        { ob r with lx := (ob r).lx + 1 } := by
      rw [ob_setLx _ (by omega), ob_wI _ hl]; rfl
    have hph' : (ob (setLx (Function.update r (wI (lxOf r)) (Word.zero w)) (lxOf r + 1))).ph ≠ 0 := by
      rw [e]; exact hph
    exact ok_sample hph hph' (by rw [e]; exact h1 hl) 1 Nat.one_pos
  · obtain ⟨hp, ht⟩ := h2 hl
    exact ok_sample hph hp ht 1 Nat.one_pos
def gAddr : GOp w → ℕ
  | .rd x _ => x
  | .wr x _ => x
  | .nop => 0
omit hw in
theorem ob_nxL (r : Regs w 1021) {j : ℕ} (hj : j + 1 < 2 ^ w) (s : DS w) :
    ob (nxL r j s) = { ob r with lx := j + 1 } := by
  unfold nxL; rw [ob_setPc, ob_setLx _ hj, ob_setDS]
theorem ok_gl {r : Regs w 1021} (gop : GOp w) (hph : (ob r).ph ≠ 0) (hj : (ob r).lx + 1 < 2 ^ w)
    (hs : gAddr gop < S) (h1 : Tr a p CL B k (ob r) { ob r with lx := (ob r).lx + 1 } 1) :
    OK a p CL B k S r (glOp gop (lxOf r) r) := by
  have e : ∀ s, ob (nxL r (lxOf r) s) = { ob r with lx := (ob r).lx + 1 } := fun s => ob_nxL r hj s
  have hph' : ∀ s, (ob (nxL r (lxOf r) s)).ph ≠ 0 := fun s => by rw [e]; exact hph
  cases gop with
  | rd x u =>
    refine ⟨hs, fun v => ⟨(Inv_iff (hph' _)).2 (by rw [e]; exact h1.1), ?_⟩⟩
    rw [Φ_eq hph, Φ_eq (hph' _)]; unfold g; rw [e]; exact h1.2
  | wr x v =>
    refine ⟨hs, (Inv_iff (hph' _)).2 (by rw [e]; exact h1.1), ?_⟩
    rw [Φ_eq hph, Φ_eq (hph' _)]; unfold g; rw [e]; exact h1.2
  | nop => exact ok_sample hph (hph' _) (by rw [e]; exact h1.mono (Nat.zero_le _)) 1 Nat.one_pos
theorem ok_gcall {K' : ℕ} (hK : K' ≤ 1021) (hK' : K' ≤ 990) (cc : GCallS w K') {r : Regs w 1021}
    (hph : (ob r).ph ≠ 0) (hI : Invo a p B k (ob r) false) (hs : cc.base + cc.Sp ≤ S)
    (hC : cc.C < MM w)
    (hret : (ob (cc.ret r)).ph ≠ 0 ∧ Tr a p CL B k (ob r) (ob (cc.ret r)) 0)
    (hev : (ob r).gc < cc.C → Tr a p CL B k (ob r) { ob r with gc := (ob r).gc + 1 } 1) :
    OK a p CL B k S r (gcallOp hK cc r) := by
  have hw1 : 1 ≤ w := by
    by_contra h; have : w = 0 := by omega
    subst this; norm_num at hw
  have hext : ∀ x : Regs w K', ob (ext r x) = ob r := fun x => ob_ext hK' r x
  have hev' : ∀ x : Regs w K', gcnt r < cc.C →
      ob (setG (ext r x) (gcnt r + 1)) = { ob r with gc := (ob r).gc + 1 } := fun x hc => by
    rw [ob_setG _ (by unfold MM at hC; omega), hext]; rfl
  unfold gcallOp
  split
  · exact ok_sample hph hret.1 hret.2 1 Nat.one_pos
  · rename_i x nx _
    split_ifs with hc
    · refine ⟨by omega, fun v => ?_⟩
      have e := hev' (nx v) hc.2
      have hph' := (show (ob (setG (ext r (nx v)) (gcnt r + 1))).ph ≠ 0 by rw [e]; exact hph)
      have ht := hev hc.2
      refine ⟨(Inv_iff hph').2 (by rw [e]; exact ht.1), ?_⟩
      rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e]; exact ht.2
    · exact ok_dead hw1 hph hI
  · rename_i x _ nx _
    split_ifs with hc
    · refine ⟨by omega, ?_⟩
      have e := hev' nx hc.2
      have hph' := (show (ob (setG (ext r nx) (gcnt r + 1))).ph ≠ 0 by rw [e]; exact hph)
      have ht := hev hc.2
      refine ⟨(Inv_iff hph').2 (by rw [e]; exact ht.1), ?_⟩
      rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e]; exact ht.2
    · exact ok_dead hw1 hph hI
  · exact ok_sampleF _ _ hph (fun i => hext _) hI
  · exact ok_queryF _ _ hph (fun i => hext _) hI
theorem ok_dop (MP : Machine w 960) (base Sp C NP : ℕ) (hNP : 0 < NP) (prg : List (LIns (DS w) w))
    {r : Regs w 1021} (hph : (ob r).ph ≠ 0) (hI : Invo a p B k (ob r) false) (hs : base + Sp ≤ S)
    (hC : C < MM w) (hev : (ob r).gc < C → Tr a p CL B k (ob r) { ob r with gc := (ob r).gc + 1 } 1) :
    OK a p CL B k S r (dopOp MP base Sp C NP hNP prg r) := by
  unfold dopOp
  split_ifs with hm
  · refine ok_gcall hw hP (by norm_num) (pCall MP base Sp C prg) hph hI hs hC ⟨?_, ?_⟩ hev
    · show (ob (pRet prg r)).ph ≠ 0
      unfold pRet; rw [ob_setMd, ob_setPc, ob_setDS]; exact hph
    · show Tr a p CL B k (ob r) (ob (pRet prg r)) 0
      unfold pRet; rw [ob_setMd, ob_setPc, ob_setDS]; exact tr_same hI
  · split
    · exact ok_sample hph (by rw [ob_setPc, ob_setDS]; exact hph) (by rw [ob_setPc, ob_setDS]; exact tr_same hI)
        1 Nat.one_pos
    · exact ok_sample hph (by rw [ob_setMd, ob_setIn]; exact hph) (by rw [ob_setMd, ob_setIn]; exact tr_same hI)
        1 Nat.one_pos
    · trivial
omit hw in
theorem ok_sampleT {r : Regs w 1021} {n : ℕ} (hn : 0 < n) (nx : Fin n → Regs w 1021) (o' : Ob)
    (hph : (ob r).ph ≠ 0) (he : ∀ i, ob (nx i) = o') (hph' : o'.ph ≠ 0) (h : Tr a p CL B k (ob r) o' 0) :
    OK a p CL B k S r (.sample n hn nx) := by
  intro i
  have hph'' : (ob (nx i)).ph ≠ 0 := by rw [he]; exact hph'
  refine ⟨(Inv_iff hph'').2 (by rw [he]; exact h.1), ?_⟩
  rw [Φ_eq hph, Φ_eq hph'']; unfold g; rw [he]; have := h.2; omega
theorem ok_circ (cc : Circ w) (nx : Regs w 1021 → Regs w 1021) {r : Regs w 1021}
    (hph : (ob r).ph ≠ 0) (hcok : COk cc) (hs : ∀ g ∈ cc, ∀ i, g.addr i < S)
    (hJ : JOk cc (ob r).ix (ob r).jv) (R : ℕ)
    (hΦ : ∀ i j, Φo a p CL { ob r with ix := i, jv := j } false = remC cc i j + R)
    (hinv : ∀ i j, JOk cc i j → Invo a p B k { ob r with ix := i, jv := j } false)
    (hend : gateAt cc (ob r).ix = none → (ob (nx r)).ph ≠ 0 ∧ Tr a p CL B k (ob r) (ob (nx r)) 0) :
    OK a p CL B k S r (cOp cc nx r) := by
  obtain ⟨hlen, har, -, hgk⟩ := hcok
  have hΦ0 : Φo a p CL (ob r) false = remC cc (ob r).ix (ob r).jv + R := hΦ _ _
  have hgo : ∀ i j, go { ob r with ix := i, jv := j } = go (ob r) := fun _ _ => rfl
  unfold cOp
  split_ifs with hsome
  · obtain ⟨gt, hgt⟩ := Option.isSome_iff_exists.1 hsome
    change gateAt cc (ob r).ix = some gt at hgt
    have hmem := gate_mem hgt
    have hk := har gt hmem
    have hk2 := hgk gt hmem
    have hcd := cost_drop hgt
    have hlt := idx_lt_len hgt
    have hJ' := hJ gt hgt
    have hix : idx r = (ob r).ix := rfl
    have hjv : (r iJ).val = (ob r).jv := rfl
    have hpr : ∀ j, prog cc (ob r).ix j = if j ≤ gt.k then j else j - 1 := fun j => by
      unfold prog; rw [hgt]
    have hrem : ∀ j, remC cc (ob r).ix j = 2 * (gt.k + OblivCircuit.Circuit.cost (cc.drop ((ob r).ix + 1))) -
        (if j ≤ gt.k then j else j - 1) := fun j => by unfold remC; rw [hcd, hpr]
    unfold embedStep
    rw [hix, hgt]
    simp only
    split_ifs with h1 h2 h3
    ·
      have h1' : (ob r).jv < gt.k := h1
      refine ⟨hs gt hmem _, fun v => ?_⟩
      have e : ob (Function.update (Function.update r (vReg (r iJ).val) v) iJ (Word.ofNat w ((r iJ).val + 1))) =
          { ob r with ix := (ob r).ix, jv := (ob r).jv + 1 } := by
        rw [ob_setJ, ob_vReg _ (by omega), ofv (by omega)]; rfl
      have hph' : (ob (Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))).ph ≠ 0 := by rw [e]; exact hph
      refine ⟨(Inv_iff hph').2 (by rw [e]; exact hinv _ _ (fun g' hg' => by
        rw [hgt] at hg'; cases hg'; omega)), ?_⟩
      rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e, hΦ, hΦ0]; dsimp only [go]
      have := rem_rd hgt h1'; omega
    ·
      have h1' : ¬ (ob r).jv < gt.k := h1
      have h2' : (ob r).jv = gt.k := h2
      refine ok_sampleT gt.m_pos _ { ob r with ix := (ob r).ix, jv := (ob r).jv + 1 } hph (fun ρ => ?_) hph ?_
      · rw [ob_setJ, ob_setR, ofv (by omega), h2']
      · refine ⟨hinv _ _ (fun g' hg' => by rw [hgt] at hg'; cases hg'; omega), ?_⟩
        rw [hΦ, hΦ0]; dsimp only [go]
        have := rem_dr hgt h2'; omega
    ·
      have h1' : ¬ (ob r).jv < gt.k := h1
      have h2' : ¬ (ob r).jv = gt.k := h2
      have h3' : (ob r).jv < 2 * gt.k + 1 := h3
      refine ⟨hs gt hmem _, ?_⟩
      have e : ob (Function.update r iJ (Word.ofNat w ((r iJ).val + 1))) =
          { ob r with ix := (ob r).ix, jv := (ob r).jv + 1 } := by
        rw [ob_setJ, ofv (by omega)]; rfl
      have hph' : (ob (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))).ph ≠ 0 := by rw [e]; exact hph
      refine ⟨(Inv_iff hph').2 (by rw [e]; exact hinv _ _ (fun g' hg' => by
        rw [hgt] at hg'; cases hg'; omega)), ?_⟩
      rw [Φ_eq hph, Φ_eq hph']; unfold g; rw [e, hΦ, hΦ0]; dsimp only [go]
      have := rem_wr hgt (by omega) h3'; omega
    ·
      have h1' : ¬ (ob r).jv < gt.k := h1
      have h2' : ¬ (ob r).jv = gt.k := h2
      have h3' : ¬ (ob r).jv < 2 * gt.k + 1 := h3
      have hn : idx r + 1 < 2 ^ w * 2 ^ w := by rw [hix]; omega
      refine ok_sampleT Nat.one_pos _ { ob r with ix := (ob r).ix + 1, jv := 0 } hph
        (fun _ => by rw [ob_advance r hn]; rfl) hph ?_
      refine ⟨hinv _ _ (fun g' _ => by omega), ?_⟩
      rw [hΦ, hΦ0]; dsimp only [go]
      have := rem_adv hgt (show (ob r).jv = 2 * gt.k + 1 by omega); omega
  · have hn : gateAt cc (ob r).ix = none := by
      rcases e : gateAt cc (ob r).ix with _ | x
      · rfl
      · exfalso; apply hsome; show (gateAt cc (idx r)).isSome; rw [show idx r = (ob r).ix from rfl, e]; rfl
    obtain ⟨hp, ht⟩ := hend hn
    exact ok_skip hph hp ht
end gen
structure SH (a : APar w) (p : RPar w) (CL : ℕ) (B : ℕ → ℕ) (S : ℕ) : Prop where
  hw : 1024 < 2 ^ w
  hL : a.L < 2 ^ w
  hBm : ∀ c c', c ≤ c' → B c ≤ B c'
  hBM : ∀ c, B c < MM w
  hCP : ∀ c, a.CP c ≤ B c
  hCX : ∀ c, p.CX c ≤ B c
  hCB : ∀ c, p.CB c ≤ B c
  hcC : ∀ i < a.L, a.cC i ≤ CL
  hCL : CL < MM w
  hcCE : ∀ i < a.L, p.cCE i < MM w
  hcCB : ∀ i < a.L, p.cCB i < MM w
  htj : ∀ c, p.tj c < a.L
  hnX : p.nX < 2 ^ w
  hnB : ∀ c, p.nB c + 1 < 2 ^ w
  hA : ∀ c, COk (p.cA c)
  hB : ∀ c, COk (p.cB c)
  hC : ∀ c, COk (p.cC c)
  sP : a.baseP + a.SpP ≤ S
  ssb : a.sbP + 990 ≤ S
  scb : ∀ i < a.L, a.cbase i + a.cSp i ≤ S
  scs : ∀ i < a.L, a.csb i + 990 ≤ S
  sX : p.xout + p.nX ≤ S
  sB : ∀ c, p.src + (p.nB c + 1) ≤ S
  sA : ∀ c, ∀ g ∈ p.cA c, ∀ i, g.addr i < S
  sBc : ∀ c, ∀ g ∈ p.cB c, ∀ i, g.addr i < S
  sC : ∀ c, ∀ g ∈ p.cC c, ∀ i, g.addr i < S
section eval
variable {a : APar w} {p : RPar w} {CL : ℕ}
theorem lvOf_ob (r : Regs w 1021) : lvOf r = (ob r).lv := rfl
theorem ctrOf_ob (r : Regs w 1021) : ctrOf r = (ob r).ctr := rfl
theorem lxOf_ob (r : Regs w 1021) : lxOf r = (ob r).lx := rfl
theorem gcnt_ob (r : Regs w 1021) : gcnt r = (ob r).gc := rfl
theorem Xs_succ (c j : ℕ) (hj : j < a.L) :
    Xs a p c j = (if p.xl c j = true then 990 + p.cCE j else 0) + Xs a p c (j + 1) := by
  unfold Xs; rw [Finset.sum_eq_sum_Ico_succ_bot hj]
theorem remC_zero (cc : Circ w) : remC cc 0 0 = 2 * OblivCircuit.Circuit.cost cc := by
  simp [remC, prog_zero]
end eval
section phases
variable {a : APar w} {p : RPar w} {CL : ℕ} {B : ℕ → ℕ} {S : ℕ} (H : SH a p CL B S) {k : ℕ} (hk : 1 ≤ k)
  {r : Regs w 1021} (hd : (ob r).dd = 0) (hI : Invo a p B k (ob r) false)
include H hk hd hI
theorem pre_ctr (hp : 1 ≤ (ob r).ph ∧ (ob r).ph ≤ 8) : (ob r).ctr = (k - 1) % MM w := by
  have h := hI.2.resolve_left (by omega)
  have := h.2.1; rw [if_pos (show Pre (ob r) false from Or.inr hp)] at this; exact this
theorem post_ctr (hp : 9 ≤ (ob r).ph) : (ob r).ctr = k % MM w := by
  have h := hI.2.resolve_left (by omega)
  have := h.2.1; rw [if_neg (show ¬ Pre (ob r) false by unfold Pre; omega)] at this; exact this
theorem lv_lt (hp : (ob r).ph = 4 ∨ (ob r).ph = 5 ∨ (ob r).ph = 6 ∨ (ob r).ph = 17 ∨ (ob r).ph = 18) :
    (ob r).lv < a.L := (hI.2.resolve_left (by omega)).2.2.1 hp
theorem B_pre (hp : 1 ≤ (ob r).ph ∧ (ob r).ph ≤ 8) : B (ob r).ctr ≤ B k :=
  H.hBm _ _ (by rw [pre_ctr H hk hd hI hp]; exact (Nat.mod_le _ _).trans (by omega))
theorem B_post (hp : 9 ≤ (ob r).ph) : B (ob r).ctr ≤ B k :=
  H.hBm _ _ (by rw [post_ctr H hk hd hI hp]; exact Nat.mod_le _ _)
theorem ok1 (hph : (ob r).ph = 1) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
  have hB := B_pre H hk hd hI (by omega)
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  by_cases hp : pcOf r < ((withR a p).pL (ctrOf r)).length ∨ mdOf r = 1
  · rw [step_1 _ r hnd hph hp]
    refine ok_dop hw _ _ _ _ _ _ _ (by omega) hI H.sP (lt_of_le_of_lt (H.hCP _) (H.hBM _)) (fun hc => ?_)
    have hc' : (ob r).gc + 1 ≤ B k := le_trans hc (le_trans (H.hCP _) hB)
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
  · rw [step_1g _ r hnd hph hp]
    refine ok_skip (by omega) ?_ ?_ <;> simp only [lkU] <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
theorem ok2 (hph : (ob r).ph = 2) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_2 _ r (by simpa [IsDead, ob] using hd) hph]
  refine ok_sv hw a.sbP spU (by omega) H.ssb (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold spU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold spU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    have : (a.L - (ob r).lv) * Wl CL ≤ a.L * Wl CL := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
theorem ok3 (hph : (ob r).ph = 3) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hL := H.hL
  rw [step_3 _ r (by simpa [IsDead, ob] using hd) hph]
  unfold lvU
  by_cases h1 : (ob r).lv < a.L
  · have h1' : lvOf r < (withR a p).L := h1
    have h1'' : lvOf r < a.L := h1
    have hW : (a.L - (ob r).lv) * Wl CL = (a.L - (ob r).lv - 1) * Wl CL + Wl CL := by
      rw [show a.L - (ob r).lv = (a.L - (ob r).lv - 1) + 1 by omega, Nat.add_mul, one_mul]; simp
    rw [if_pos h1']
    by_cases h2 : (withR a p).full (ctrOf r) (lvOf r) = true
    · rw [if_pos h2]
      refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
      · simp
      · have := hI
        simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
        refine ⟨⟨this.1, this.2, h1⟩, ?_⟩
        simp only [Wl] at hW ⊢; omega
    · rw [if_neg h2]
      refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
      · simp [hph]
      · have := hI
        simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
        have hW2 : (a.L - ((ob r).lv + 1)) * Wl CL = (a.L - (ob r).lv - 1) * Wl CL := by rw [Nat.sub_sub]
        omega
  · have h1' : ¬ lvOf r < (withR a p).L := h1
    rw [if_neg h1']
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
theorem ok4 (hph : (ob r).ph = 4) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have hlv := lv_lt H hk hd hI (by omega)
  rw [step_4 _ r (by simpa [IsDead, ob] using hd) hph]
  refine ok_ld hw _ ldU (by omega) (H.scs _ hlv) (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold ldU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold ldU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok5 (hph : (ob r).ph = 5) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have hlv := lv_lt H hk hd hI (by omega)
  have hcl := H.hcC _ hlv
  rw [step_5 _ r (by simpa [IsDead, ob] using hd) hph]
  refine ok_gcall hw hC9 (by norm_num) _ (by omega) hI (H.scb _ hlv) (lt_of_le_of_lt hcl H.hCL) ⟨?_, ?_⟩
    (fun hc => ?_)
  · show (ob (setLx (setPh r 6) 0)).ph ≠ 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · show Tr a p CL B k (ob r) (ob (setLx (setPh r 6) 0)) 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
  · have hc' : (ob r).gc < CL := lt_of_lt_of_le hc hcl
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok6 (hph : (ob r).ph = 6) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hlv := lv_lt H hk hd hI (by omega)
  have hL := H.hL
  rw [step_6 _ r (by simpa [IsDead, ob] using hd) hph]
  have hlv' : lvOf r < a.L := hlv
  refine ok_sv hw _ svU (by omega) (H.scs _ hlv) (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold svU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold svU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    have hW2 : (a.L - ((ob r).lv + 1)) * Wl CL = (a.L - (ob r).lv - 1) * Wl CL := by rw [Nat.sub_sub]
    omega
theorem ok7 (hph : (ob r).ph = 7) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_7 _ r (by simpa [IsDead, ob] using hd) hph]
  refine ok_ld hw _ riU (by omega) H.ssb (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold riU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold riU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok8 (hph : (ob r).ph = 8) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
  have hB := B_pre H hk hd hI (by omega)
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have hc0 := pre_ctr H hk hd hI (by omega)
  by_cases hp : pcOf r < ((withR a p).pI (ctrOf r)).length ∨ mdOf r = 1
  · rw [step_8 _ r hnd hph hp]
    refine ok_dop hw _ _ _ _ _ _ _ (by omega) hI H.sP (lt_of_le_of_lt (H.hCP _) (H.hBM _)) (fun hc => ?_)
    have hc' : (ob r).gc + 1 ≤ B k := le_trans hc (le_trans (H.hCP _) hB)
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
  · rw [step_8g _ r hnd hph hp]
    have hk' : ((ob r).ctr + 1) % MM w = k % MM w := by
      rw [hc0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hk]
    refine ok_skip (by omega) ?_ ?_ <;> simp only [finU] <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      exact ⟨this.1, hk'⟩
theorem ok9 (hph : (ob r).ph = 9) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_9 _ r (by simpa [IsDead, ob] using hd) hph]
  unfold dueU
  by_cases h1 : a.due (ob r).ctr = true
  · rw [if_pos (show (withR a p).due (ctrOf r) = true from h1)]
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      simp [Rb, h1]
      exact this
  · rw [if_neg (show ¬ (withR a p).due (ctrOf r) = true from h1)]
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      exact this
theorem ok10 (hph : (ob r).ph = 10) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_10 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_skip (by omega) ?_ ?_ <;> unfold r10U <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
  · simp
  · have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    simp [R10] at this ⊢
    try exact this
theorem ok12 (hph : (ob r).ph = 12) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
  have hB := B_post H hk hd hI (by omega)
  have hnX := H.hnX
  by_cases hx : lxOf r < p.nX
  · by_cases hp : pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1
    · rw [step_12d a p r hnd hph hx hp]
      refine ok_dop hw _ _ _ _ _ _ _ (by omega) hI H.sP (lt_of_le_of_lt (H.hCX _) (H.hBM _)) (fun hc => ?_)
      have hc' : (ob r).gc + 1 ≤ B k := le_trans hc (le_trans (H.hCX _) hB)
      have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
    · rw [step_12g a p r hnd hph hx hp]
      refine ok_gl hw _ (by omega) (by show lxOf r + 1 < 2 ^ w; omega)
        (by show p.xout + lxOf r < S; have := H.sX; omega) ?_
      have hx' : (ob r).lx < p.nX := hx
      have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
  · rw [step_12e a p r hnd hph hx]
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
theorem ok13 (hph : (ob r).ph = 13) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_13 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_sv hw a.sbP spR (by omega) H.ssb (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold spR; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold spR; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok_zc (kk : ℕ) (hph : (ob r).ph = kk) (hkk : kk = 14 ∨ kk = 19 ∨ kk = 24)
    (hs : (oramM (withR a p)).step r = Rebuild.zC kk r) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [hs]
  unfold Rebuild.zC
  refine ok_z hw _ (by omega) (fun hl => ?_) (fun hl => ⟨?_, ?_⟩)
  · have := hI
    rcases hkk with rfl | rfl | rfl <;> simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢ <;> exact this
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    rcases hkk with rfl | rfl | rfl <;> simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢ <;> simp [JOk, remC_zero, R14, R19, R24] at this ⊢ <;>
      first | exact this | omega
theorem ok15 (hph : (ob r).ph = 15) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_15 a p r (by simpa [IsDead, ob] using hd) hph]
  have hJ : JOk (p.cA (ob r).ctr) (ob r).ix (ob r).jv := (hI.2.resolve_left (by omega)).2.2.2.1 hph
  refine ok_circ hw _ _ (by omega) (H.hA _) (H.sA _) hJ (Xs a p (ob r).ctr 0 + R19 p (ob r).ctr)
    (fun i j => ?_) (fun i j hj => ?_) (fun _ => ⟨?_, ?_⟩)
  · simp [Φo, phi, hph, hd, ctrOf_ob]; omega
  · have := hI; simp [Invo, Live, Pre, go, Park, hph, hd] at this ⊢; exact ⟨this.1, this.2.1, hj⟩
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok20 (hph : (ob r).ph = 20) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_20 a p r (by simpa [IsDead, ob] using hd) hph]
  have hJ : JOk (p.cB (ob r).ctr) (ob r).ix (ob r).jv := (hI.2.resolve_left (by omega)).2.2.2.2.1 hph
  refine ok_circ hw _ _ (by omega) (H.hB _) (H.sBc _) hJ (R21 p (ob r).ctr)
    (fun i j => ?_) (fun i j hj => ?_) (fun _ => ⟨?_, ?_⟩)
  · simp [Φo, phi, hph, hd, ctrOf_ob]
  · have := hI; simp [Invo, Live, Pre, go, Park, hph, hd] at this ⊢; exact ⟨this.1, this.2.1, hj⟩
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok25 (hph : (ob r).ph = 25) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_25 a p r (by simpa [IsDead, ob] using hd) hph]
  have hJ : JOk (p.cC (ob r).ctr) (ob r).ix (ob r).jv := (hI.2.resolve_left (by omega)).2.2.2.2.2 hph
  refine ok_circ hw _ _ (by omega) (H.hC _) (H.sC _) hJ (R26 p (ob r).ctr)
    (fun i j => ?_) (fun i j hj => ?_) (fun _ => ⟨?_, ?_⟩)
  · simp [Φo, phi, hph, hd, R26, ctrOf_ob]
  · have := hI; simp [Invo, Live, Pre, go, Park, hph, hd] at this ⊢; exact ⟨this.1, this.2.1, hj⟩
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    obtain ⟨h1, h2, -⟩ := this
    simp [h1, h2, R26]
theorem ok16 (hph : (ob r).ph = 16) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hL := H.hL
  rw [step_16 a p r (by simpa [IsDead, ob] using hd) hph]
  unfold xlU
  by_cases h1 : (ob r).lv < a.L
  · have h1' : lvOf r < a.L := h1
    have hX := Xs_succ (a := a) (p := p) (ob r).ctr (ob r).lv h1
    rw [if_pos h1']
    by_cases h2 : p.xl (ob r).ctr (ob r).lv = true
    · rw [if_pos (show p.xl (ctrOf r) (lvOf r) = true from h2)]
      rw [if_pos h2] at hX
      refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
      · simp
      · have := hI
        simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
        refine ⟨⟨this.1, this.2, h1⟩, ?_⟩
        omega
    · rw [if_neg (show ¬ p.xl (ctrOf r) (lvOf r) = true from h2)]
      rw [if_neg h2] at hX
      refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
      · simp [hph]
      · have := hI
        simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
        omega
  · have h1' : ¬ lvOf r < a.L := h1
    rw [if_neg h1']
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
theorem ok17 (hph : (ob r).ph = 17) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have hlv := lv_lt H hk hd hI (by omega)
  rw [step_17 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_ld hw _ ldE (by omega) (H.scs _ hlv) (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold ldE; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold ldE; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok18 (hph : (ob r).ph = 18) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hL := H.hL
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have hlv := lv_lt H hk hd hI (by omega)
  have hlv' : lvOf r < a.L := hlv
  rw [step_18 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_gcall hw hC9 (by norm_num) _ (by omega) hI (H.scb _ hlv) (H.hcCE _ hlv) ⟨?_, ?_⟩ (fun hc => ?_)
  · show (ob (setLx (setLv (setPh r 16) (lvOf r + 1)) 0)).ph ≠ 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · show Tr a p CL B k (ob r) (ob (setLx (setLv (setPh r 16) (lvOf r + 1)) 0)) 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
  · have hc' : (ob r).gc < p.cCE (ob r).lv := hc
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok21 (hph : (ob r).ph = 21) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  rw [step_21 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_z hw _ (by omega) (fun hl => ?_) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢; exact this
  · unfold bnx; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold bnx; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    simp [R21] at this ⊢
    try exact this
theorem ok22 (hph : (ob r).ph = 22) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hM : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have ht := H.htj (ob r).ctr
  rw [step_22 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_gcall hw hC9 (by norm_num) _ (by omega) hI (H.scb _ ht) (H.hcCB _ ht) ⟨?_, ?_⟩ (fun hc => ?_)
  · show (ob (setLx (setPh r 23) 0)).ph ≠ 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · show Tr a p CL B k (ob r) (ob (setLx (setPh r 23) 0)) 0
    simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
  · have hc' : (ob r).gc < p.cCB (p.tj (ob r).ctr) := hc
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok23 (hph : (ob r).ph = 23) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have ht := H.htj (ob r).ctr
  rw [step_23 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_sv hw _ _ (by omega) (H.scs _ ht) (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok26 (hph : (ob r).ph = 26) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_26 a p r (by simpa [IsDead, ob] using hd) hph]
  refine ok_ld hw _ bI (by omega) H.ssb (fun hl => ⟨?_, ?_⟩) (fun hl => ⟨?_, ?_⟩)
  · have := hI; simp [Invo, Live, Pre, go, Park, hph] at this ⊢; exact this
  · simp [Φo, phi, go, Park, hph, hd]; omega
  · unfold bI; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]; simp
  · unfold bI; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    have := hI
    simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
    omega
theorem ok27 (hph : (ob r).ph = 27) : OK a p CL B k S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
  have hB := B_post H hk hd hI (by omega)
  have hnB := H.hnB (ob r).ctr
  by_cases hx : lxOf r < p.nB (ctrOf r) + 1
  · by_cases hp : pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1
    · rw [step_27d a p r hnd hph hx hp]
      refine ok_dop hw _ _ _ _ _ _ _ (by omega) hI H.sP (lt_of_le_of_lt (H.hCB _) (H.hBM _)) (fun hc => ?_)
      have hc' : (ob r).gc + 1 ≤ B k := le_trans hc (le_trans (H.hCB _) hB)
      have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
    · rw [step_27g a p r hnd hph hx hp]
      have hx' : (ob r).lx < p.nB (ob r).ctr + 1 := hx
      refine ok_gl hw _ (by omega) (by show (ob r).lx + 1 < 2 ^ w; omega)
        (by show p.src + (ob r).lx < S; have := H.sB (ob r).ctr; omega) ?_
      have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      omega
  · rw [step_27e a p r hnd hph hx]
    refine ok_skip (by omega) ?_ ?_ <;> simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
    · simp
    · have := hI
      simp [Tr, Invo, Live, Pre, Φo, phi, go, Park, hph, hd, lvOf_ob, ctrOf_ob, lxOf_ob, gcnt_ob] at this ⊢
      exact this
theorem ok11 (hph : (ob r).ph = 11) : OpOK (Φ a p CL) g (Inv a p B k) S r ((oramM (withR a p)).step r) := by
  have hw := H.hw
  rw [step_11 _ r (by simpa [IsDead, ob] using hd) hph]
  intro _
  have e : ob (ansU r) = { ob r with ph := 0 } := by unfold ansU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
  have h1 : (ansU r 1).val = 2 ^ w - 1 := by
    simp only [ansU, setPh]
    rw [Function.update_of_ne (by decide), Function.update_self]
    exact ofv (by omega)
  have hm : mk (ansU r) = true := by simp only [mk, decide_eq_true_eq]; exact h1
  have hc := post_ctr H hk hd hI (by omega)
  refine ⟨?_, ?_⟩
  · show Invo a p B k (ob (ansU r)) (mk (ansU r))
    rw [e, hm]
    have := hI
    simp [Invo, Live, Pre, go, Park, hph, hd] at this ⊢
    exact this
  · show Φo a p CL (ob (ansU r)) (mk (ansU r)) + go (ob r) ≤ Φo a p CL (ob r) (mk r) + go (ob (ansU r))
    rw [e, hm, Φo_m (show (ob r).ph ≠ 0 by omega) (mk r) false]
    simp [Φo, go, Park, hph]
end phases
section main
variable {a : APar w} {p : RPar w} {CL : ℕ} {B : ℕ → ℕ} {S : ℕ}
theorem stepOK (H : SH a p CL B S) {k : ℕ} (hk : 1 ≤ k) :
    Pot.StepOK (oramM (withR a p)) (Φ a p CL) g (Inv a p B k) S := by
  refine stepOK_of _ _ _ _ _ (fun r hI => ?_)
  have hw := H.hw
  by_cases hd : (ob r).dd = 0
  swap
  · have : (oramM (withR a p)).step r = .halt := by
      simp only [oramM, deadM]; rw [if_pos (by simpa [IsDead, ob] using hd)]
    rw [this]; trivial
  have hph27 : (ob r).ph ≤ 27 := (hI.2.resolve_left (by omega)).1
  by_cases h0 : (ob r).ph = 0
  · by_cases hm : (r 1).val = 2 ^ w - 1
    · rw [step_halt _ r h0 hm]; trivial
    · rw [step_0 _ r (by simpa [IsDead, ob] using hd) h0 hm]
      have hmk : mk r = false := by simp [mk, hm]
      have hI' : Invo a p B k (ob r) false := hmk ▸ hI
      intro _
      have e : ob (entU r) = { ob r with ph := 1 } := by unfold entU; simp (disch := first | decide | omega) only [ob_setPh, ob_setLx, ob_setLv, ob_setG, ob_saveG, ob_restoreG, ob_setCtr, ob_setPc, ob_setMd, ob_setDS, ob_setIn, ob_cpre, ob_ansL, ob_upd]
      have hp1 : (ob (entU r)).ph ≠ 0 := by rw [e]; simp
      refine ⟨(Inv_iff hp1).2 ?_, ?_⟩
      · rw [e]; have := hI'; simp [Invo, Live, Pre, go, Park, h0, hd] at this ⊢; exact this
      · rw [Φ_eq hp1]; unfold Φ g; rw [hmk, e]; simp [Φo, phi, go, Park, h0, hd]
  · have hI' : Invo a p B k (ob r) false := (Invo_m h0 _ _).1 hI
    have hp : (ob r).ph = 1 ∨ (ob r).ph = 2 ∨ (ob r).ph = 3 ∨ (ob r).ph = 4 ∨ (ob r).ph = 5 ∨
        (ob r).ph = 6 ∨ (ob r).ph = 7 ∨ (ob r).ph = 8 ∨ (ob r).ph = 9 ∨ (ob r).ph = 10 ∨
        (ob r).ph = 11 ∨ (ob r).ph = 12 ∨ (ob r).ph = 13 ∨ (ob r).ph = 14 ∨ (ob r).ph = 15 ∨
        (ob r).ph = 16 ∨ (ob r).ph = 17 ∨ (ob r).ph = 18 ∨ (ob r).ph = 19 ∨ (ob r).ph = 20 ∨
        (ob r).ph = 21 ∨ (ob r).ph = 22 ∨ (ob r).ph = 23 ∨ (ob r).ph = 24 ∨ (ob r).ph = 25 ∨
        (ob r).ph = 26 ∨ (ob r).ph = 27 := by omega
    have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h
    · exact ok1 H hk hd hI' h
    · exact ok2 H hk hd hI' h
    · exact ok3 H hk hd hI' h
    · exact ok4 H hk hd hI' h
    · exact ok5 H hk hd hI' h
    · exact ok6 H hk hd hI' h
    · exact ok7 H hk hd hI' h
    · exact ok8 H hk hd hI' h
    · exact ok9 H hk hd hI' h
    · exact ok10 H hk hd hI' h
    · exact ok11 H hk hd hI' h
    · exact ok12 H hk hd hI' h
    · exact ok13 H hk hd hI' h
    · exact ok_zc H hk hd hI' 14 h (Or.inl rfl) (step_14 a p r hnd h)
    · exact ok15 H hk hd hI' h
    · exact ok16 H hk hd hI' h
    · exact ok17 H hk hd hI' h
    · exact ok18 H hk hd hI' h
    · exact ok_zc H hk hd hI' 19 h (Or.inr (Or.inl rfl)) (step_19 a p r hnd h)
    · exact ok20 H hk hd hI' h
    · exact ok21 H hk hd hI' h
    · exact ok22 H hk hd hI' h
    · exact ok23 H hk hd hI' h
    · exact ok_zc H hk hd hI' 24 h (Or.inr (Or.inr rfl)) (step_24 a p r hnd h)
    · exact ok25 H hk hd hI' h
    · exact ok26 H hk hd hI' h
    · exact ok27 H hk hd hI' h
end main
end Headline.HStep
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Headline.HRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall Headline.Access Headline.Rebuild Headline.XLoop Headline.BCall PerfORAM.EmbedR Headline.HObs Headline.HStep
variable {w : ℕ}
section nh
theorem skip_ne (r : Regs w 1021) : skipOp r ≠ .halt := by intro h; cases h
theorem ld_ne (sb : ℕ) (nx : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : ldOp sb nx r ≠ .halt := by
  unfold ldOp; split_ifs <;> intro h <;> cases h
theorem sv_ne (sb : ℕ) (nx : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : svOp sb nx r ≠ .halt := by
  unfold svOp; split_ifs <;> intro h <;> cases h
theorem z_ne (nx : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : zOp nx r ≠ .halt := by
  unfold zOp; split_ifs <;> intro h <;> cases h
theorem gl_ne (gop : GOp w) (j : ℕ) (r : Regs w 1021) : glOp gop j r ≠ .halt := by
  cases gop <;> intro h <;> cases h
theorem gcall_ne {K : ℕ} (hK : K ≤ 1021) (cc : GCallS w K) (r : Regs w 1021) : gcallOp hK cc r ≠ .halt := by
  unfold gcallOp
  split
  · intro h; cases h
  · split_ifs <;> intro h <;> cases h
  · split_ifs <;> intro h <;> cases h
  · intro h; cases h
  · intro h; cases h
theorem dop_ne (MP : Machine w 960) (base Sp C NP : ℕ) (hNP : 0 < NP) (prg : List (LIns (DS w) w))
    (r : Regs w 1021) (hg : pcOf r < prg.length ∨ mdOf r = 1) : dopOp MP base Sp C NP hNP prg r ≠ .halt := by
  unfold dopOp
  split_ifs with hm
  · exact gcall_ne _ _ _
  · have hp : pcOf r < prg.length := hg.resolve_right hm
    rw [List.getElem?_eq_getElem hp]
    split
    · intro h; cases h
    · intro h; cases h
    · rename_i h; cases h
theorem cop_ne (cc : Circ w) (nx : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : Rebuild.cOp cc nx r ≠ .halt := by
  unfold Rebuild.cOp
  split_ifs with hs
  · obtain ⟨gt, hgt⟩ := Option.isSome_iff_exists.1 hs
    unfold embedStep
    rw [hgt]
    simp only
    split_ifs <;> intro h <;> cases h
  · exact skip_ne _
variable {a : APar w} {p : RPar w} {CL : ℕ} {B : ℕ → ℕ} {k : ℕ}
theorem nhalt {r : Regs w 1021} (hd : (ob r).dd = 0) (hph : (ob r).ph ≤ 27)
    (hm : ¬ ((ob r).ph = 0 ∧ (r 1).val = 2 ^ w - 1)) : (oramM (withR a p)).step r ≠ .halt := by
  have hnd : ¬ IsDead r := by simpa [IsDead, ob] using hd
  have hp : (ob r).ph = 0 ∨ (ob r).ph = 1 ∨ (ob r).ph = 2 ∨ (ob r).ph = 3 ∨ (ob r).ph = 4 ∨ (ob r).ph = 5 ∨
      (ob r).ph = 6 ∨ (ob r).ph = 7 ∨ (ob r).ph = 8 ∨ (ob r).ph = 9 ∨ (ob r).ph = 10 ∨
      (ob r).ph = 11 ∨ (ob r).ph = 12 ∨ (ob r).ph = 13 ∨ (ob r).ph = 14 ∨ (ob r).ph = 15 ∨
      (ob r).ph = 16 ∨ (ob r).ph = 17 ∨ (ob r).ph = 18 ∨ (ob r).ph = 19 ∨ (ob r).ph = 20 ∨
      (ob r).ph = 21 ∨ (ob r).ph = 22 ∨ (ob r).ph = 23 ∨ (ob r).ph = 24 ∨ (ob r).ph = 25 ∨
      (ob r).ph = 26 ∨ (ob r).ph = 27 := by omega
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h
  · rw [step_0 _ r hnd h (fun e => hm ⟨h, e⟩)]; exact skip_ne _
  · by_cases hg : pcOf r < ((withR a p).pL (ctrOf r)).length ∨ mdOf r = 1
    · rw [step_1 _ r hnd h hg]; exact dop_ne _ _ _ _ _ _ _ _ hg
    · rw [step_1g _ r hnd h hg]; exact skip_ne _
  · rw [step_2 _ r hnd h]; exact sv_ne _ _ _
  · rw [step_3 _ r hnd h]; exact skip_ne _
  · rw [step_4 _ r hnd h]; exact ld_ne _ _ _
  · rw [step_5 _ r hnd h]; exact gcall_ne _ _ _
  · rw [step_6 _ r hnd h]; exact sv_ne _ _ _
  · rw [step_7 _ r hnd h]; exact ld_ne _ _ _
  · by_cases hg : pcOf r < ((withR a p).pI (ctrOf r)).length ∨ mdOf r = 1
    · rw [step_8 _ r hnd h hg]; exact dop_ne _ _ _ _ _ _ _ _ hg
    · rw [step_8g _ r hnd h hg]; exact skip_ne _
  · rw [step_9 _ r hnd h]; exact skip_ne _
  · rw [step_10 a p r hnd h]; exact skip_ne _
  · rw [step_11 _ r hnd h]; exact skip_ne _
  · by_cases hx : lxOf r < p.nX
    · by_cases hg : pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1
      · rw [step_12d a p r hnd h hx hg]; exact dop_ne _ _ _ _ _ _ _ _ hg
      · rw [step_12g a p r hnd h hx hg]; exact gl_ne _ _ _
    · rw [step_12e a p r hnd h hx]; exact skip_ne _
  · rw [step_13 a p r hnd h]; exact sv_ne _ _ _
  · rw [step_14 a p r hnd h]; exact z_ne _ _
  · rw [step_15 a p r hnd h]; exact cop_ne _ _ _
  · rw [step_16 a p r hnd h]; exact skip_ne _
  · rw [step_17 a p r hnd h]; exact ld_ne _ _ _
  · rw [step_18 a p r hnd h]; exact gcall_ne _ _ _
  · rw [step_19 a p r hnd h]; exact z_ne _ _
  · rw [step_20 a p r hnd h]; exact cop_ne _ _ _
  · rw [step_21 a p r hnd h]; exact z_ne _ _
  · rw [step_22 a p r hnd h]; exact gcall_ne _ _ _
  · rw [step_23 a p r hnd h]; exact sv_ne _ _ _
  · rw [step_24 a p r hnd h]; exact z_ne _ _
  · rw [step_25 a p r hnd h]; exact cop_ne _ _ _
  · rw [step_26 a p r hnd h]; exact ld_ne _ _ _
  · by_cases hx : lxOf r < p.nB (ctrOf r) + 1
    · by_cases hg : pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1
      · rw [step_27d a p r hnd h hx hg]; exact dop_ne _ _ _ _ _ _ _ _ hg
      · rw [step_27g a p r hnd h hx hg]; exact gl_ne _ _ _
    · rw [step_27e a p r hnd h hx]; exact skip_ne _
end nh
section run
variable {K : ℕ} (M : Machine w K) (Φ' g' : Regs w K → ℕ) (Inv' : ℕ → Regs w K → Prop) (Ac : ℕ → ℕ)
  (S : ℕ) (O : Oracle w)
theorem realRun_potH {N : ℕ} (fuel : ℕ) (A : Adversary w N)
    (hS : ∀ j, 1 ≤ j → Pot.StepOK M Φ' g' (Inv' j) S)
    (hH : ∀ j r (q : Req w N), 1 ≤ j → Inv' j r → M.step r = .halt →
      Inv' (j + 1) (setIn r q.encode) ∧ Φ' (setIn r q.encode) ≤ Φ' r + Ac j ∧ g' (setIn r q.encode) = g' r) :
    ∀ (T j₀ : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w), 1 ≤ j₀ → Inv' j₀ r → M.step r = .halt →
      some h' ∈ (realRun M fuel O A T r m h).support →
      ∃ r', Inv' (j₀ + T) r' ∧
        (h'.map fun x => x.2.length).sum + Φ' r' + g' r ≤
          (h.map fun x => x.2.length).sum + Φ' r + ∑ j ∈ Finset.range T, Ac (j₀ + j) + g' r' ∧
        ∀ x ∈ h', x ∈ h ∨ ∀ e ∈ x.2, e.2 < S := by
  intro T
  induction T with
  | zero =>
    intro j₀ r m h h' _ hI _ hh
    rw [mem_support_realRun_zero] at hh
    cases hh
    exact ⟨r, by simpa using hI, by simp, fun x hx => Or.inl hx⟩
  | succ T ih =>
    intro j₀ r m h h' hj hI hhalt hh
    obtain ⟨r1, m1, tr, hrun, hrest⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨hI1, hΦ1, hg1⟩ := hH j₀ r (A h) hj hI hhalt
    obtain ⟨hIr, hpr, har⟩ := Pot.run_pot M Φ' g' (Inv' (j₀ + 1)) S O (hS (j₀ + 1) (by omega)) fuel _ m r1 m1 tr
      hI1 hrun
    have hh1 := halt_of_mem_support M O _ _ _ _ _ _ hrun
    obtain ⟨r', hI', hp', ha'⟩ := ih (j₀ + 1) r1 m1 (h ++ [(r1 0, tr)]) h' (by omega) hIr hh1 hrest
    refine ⟨r', by rw [show j₀ + (T + 1) = j₀ + 1 + T by ring]; exact hI', ?_, ?_⟩
    · rw [Finset.sum_range_succ', Nat.add_zero]
      have e : ∑ j ∈ Finset.range T, Ac (j₀ + (j + 1)) = ∑ j ∈ Finset.range T, Ac (j₀ + 1 + j) :=
        Finset.sum_congr rfl (fun j _ => by rw [show j₀ + (j + 1) = j₀ + 1 + j by ring])
      rw [e]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, Nat.add_zero] at hp'
      rw [hg1] at hpr
      omega
    · intro x hx
      rcases ha' x hx with hx' | hx'
      · rcases List.mem_append.1 hx' with hx'' | hx''
        · exact Or.inl hx''
        · simp only [List.mem_singleton] at hx''
          subst hx''
          exact Or.inr har
      · exact Or.inr hx'
theorem cost_potH {N : ℕ} (fuel : ℕ) (A : Adversary w N)
    (hS : ∀ j, 1 ≤ j → Pot.StepOK M Φ' g' (Inv' j) S)
    (hH : ∀ j r (q : Req w N), 1 ≤ j → Inv' j r → M.step r = .halt →
      Inv' (j + 1) (setIn r q.encode) ∧ Φ' (setIn r q.encode) ≤ Φ' r + Ac j ∧ g' (setIn r q.encode) = g' r)
    (G : ℕ → ℕ) (hG : ∀ j r, 1 ≤ j → Inv' j r → g' r ≤ G j)
    (h0 : ∀ q : Req w N, Inv' 1 (setIn (fun _ => Word.zero w) q.encode) ∧
      Φ' (setIn (fun _ => Word.zero w) q.encode) ≤ Φ' (fun _ => Word.zero w) + Ac 0 ∧
      g' (setIn (fun _ => Word.zero w) q.encode) = 0)
    (T : ℕ) (h : Hist w)
    (hh : some h ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support) :
    (h.map fun x => x.2.length).sum ≤ Φ' (fun _ => Word.zero w) + ∑ j ∈ Finset.range T, Ac j + G T ∧
      ∀ x ∈ h, ∀ e ∈ x.2, e.2 < S := by
  cases T with
  | zero =>
    rw [mem_support_realRun_zero] at hh
    cases hh
    simp
  | succ n =>
    obtain ⟨r1, m1, tr, hrun, hrest⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨hI1, hΦ1, hg1⟩ := h0 (A [])
    obtain ⟨hIr, hpr, har⟩ := Pot.run_pot M Φ' g' (Inv' 1) S O (hS 1 le_rfl) fuel _ _ r1 m1 tr hI1 hrun
    have hh1 := halt_of_mem_support M O _ _ _ _ _ _ hrun
    obtain ⟨r', hI', hp', ha'⟩ := realRun_potH M Φ' g' Inv' Ac S O fuel A hS hH n 1 r1 m1 _ h le_rfl hIr hh1 hrest
    have hg := hG (1 + n) r' (by omega) hI'
    rw [show 1 + n = n + 1 by ring] at hg
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ']
      have e : ∑ j ∈ Finset.range n, Ac (j + 1) = ∑ j ∈ Finset.range n, Ac (1 + j) :=
        Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm])
      rw [e]
      simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at hp'
      rw [hg1] at hpr
      omega
    · intro x hx e he
      rcases ha' x hx with hx' | hx'
      · simp only [List.nil_append, List.mem_singleton] at hx'
        subst hx'
        exact har e he
      · exact hx' e he
end run
section disp
variable {a : APar w} {p : RPar w} {CL : ℕ} {B : ℕ → ℕ} {S : ℕ}
theorem ob_zero : ob (fun _ => Word.zero w : Regs w 1021) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp [ob, phOf, lxOf, lvOf, ctrOf, gcnt, pgOf, idx, Word.zero]
theorem mk_setIn {N : ℕ} (hN : N + 1 < 2 ^ w) (r : Regs w 1021) (q : Req w N) : mk (setIn r q.encode) = false := by
  have : (setIn r q.encode 1).val = q.addr.val := by
    simp only [setIn, Req.encode]
    rw [dif_pos (by decide)]
    show (Word.ofNat w q.addr.val).val = q.addr.val
    exact ofv (by have := q.addr.isLt; omega)
  simp only [mk, decide_eq_false_iff_not]
  rw [this]; have := q.addr.isLt; omega
theorem hand {N : ℕ} (H : SH a p CL B S) (hN : N + 1 < 2 ^ w) (Ac : ℕ → ℕ)
    (hAc : ∀ j, 1980 + a.L * Wl CL + Rb a p ((j + 1) % MM w) ≤ Ac j)
    (j : ℕ) (r : Regs w 1021) (q : Req w N) (hj : 1 ≤ j) (hI : HStep.Inv a p B j r)
    (hh : (oramM (withR a p)).step r = .halt) :
    HStep.Inv a p B (j + 1) (setIn r q.encode) ∧ Φ a p CL (setIn r q.encode) ≤ Φ a p CL r + Ac j ∧
      g (setIn r q.encode) = g r := by
  have e := ob_setIn r q.encode
  have hm := mk_setIn hN r q
  have hBj := H.hBm j (j + 1) (by omega)
  unfold HStep.Inv at hI
  refine ⟨?_, ?_, by unfold g; rw [e]⟩
  · show Invo a p B (j + 1) (ob (setIn r q.encode)) (mk (setIn r q.encode))
    rw [e, hm]
    by_cases hd : (ob r).dd = 0
    · have hph := (hI.2.resolve_left (by omega)).1
      have hfin : (ob r).ph = 0 ∧ (r 1).val = 2 ^ w - 1 := by
        by_contra hc; exact nhalt hd hph hc hh
      have hmk : mk r = true := by simp [mk, hfin.2]
      rw [hmk] at hI
      have hc : (ob r).ctr = j % MM w := by
        have := (hI.2.resolve_left (by omega)).2.1
        rwa [if_neg (by simp [Pre, hfin.1])] at this
      refine ⟨le_trans hI.1 hBj, Or.inr ⟨by omega, ?_, by omega, by omega, by omega, by omega⟩⟩
      rw [if_pos (show Pre (ob r) false from Or.inl ⟨hfin.1, rfl⟩)]; rw [hc, Nat.add_sub_cancel]
    · exact ⟨le_trans hI.1 hBj, Or.inl hd⟩
  · show Φo a p CL (ob (setIn r q.encode)) (mk (setIn r q.encode)) ≤ Φo a p CL (ob r) (mk r) + Ac j
    rw [e, hm]
    by_cases hd : (ob r).dd = 0
    · have hph := (hI.2.resolve_left (by omega)).1
      have hfin : (ob r).ph = 0 ∧ (r 1).val = 2 ^ w - 1 := by
        by_contra hc; exact nhalt hd hph hc hh
      have hmk : mk r = true := by simp [mk, hfin.2]
      rw [hmk] at hI ⊢
      have hc : (ob r).ctr = j % MM w := by
        have := (hI.2.resolve_left (by omega)).2.1
        rwa [if_neg (by simp [Pre, hfin.1])] at this
      have := hAc j
      simp only [Φo, hd, hfin.1, phi, hc, Nat.mod_add_mod]
      simp
      exact this
    · simp [Φo, hd]
theorem cost_disp {N : ℕ} (H : SH a p CL B S) (hN : N + 1 < 2 ^ w) (Ac : ℕ → ℕ)
    (hAc : ∀ j, 1980 + a.L * Wl CL + Rb a p ((j + 1) % MM w) ≤ Ac j) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) (T : ℕ) (h : Hist w)
    (hh : some h ∈ (realRun (oramM (withR a p)) fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support) :
    (h.map fun x => x.2.length).sum ≤
        (1980 + a.L * Wl CL + Rb a p (1 % MM w)) + ∑ j ∈ Finset.range T, Ac j + B T ∧
      ∀ x ∈ h, ∀ e ∈ x.2, e.2 < S := by
  have hw := H.hw
  have hz := ob_zero (w := w)
  have hmz : mk (fun _ => Word.zero w : Regs w 1021) = false := by
    simp only [mk, decide_eq_false_iff_not]; show (0 : ℕ) ≠ 2 ^ w - 1; omega
  have hΦ0 : Φ a p CL (fun _ => Word.zero w) = 1980 + a.L * Wl CL + Rb a p (1 % MM w) := by
    unfold Φ; rw [hz, hmz]; simp [Φo, phi]
  have := cost_potH (oramM (withR a p)) (Φ a p CL) g (HStep.Inv a p B) Ac S O fuel A
    (fun j hj => stepOK H hj) (fun j r q hj hI hh => hand H hN Ac hAc j r q hj hI hh) B
    (fun j r _ hI => hI.1) (fun q => ?_) T h hh
  · rw [hΦ0] at this; exact this
  · have e := ob_setIn (fun _ => Word.zero w : Regs w 1021) q.encode
    have hm := mk_setIn hN (fun _ => Word.zero w : Regs w 1021) q
    refine ⟨?_, ?_, ?_⟩
    · unfold HStep.Inv; rw [e, hm, hz]
      refine ⟨by simp [go, Park], Or.inr ⟨by simp, ?_, by simp, by simp, by simp, by simp⟩⟩
      rw [if_pos (show Pre _ false from Or.inl ⟨rfl, rfl⟩)]; simp
    · unfold Φ; rw [e, hm, hmz]; omega
    · unfold g; rw [e, hz]; rfl
end disp
end Headline.HRun
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Headline.HCB
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched Headline.Access Headline.Rebuild Headline.HStep Headline.HRun
variable {w : ℕ}
section addr
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
theorem zone_top : aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  rw [← zone_end I nT n2 m₁ m₂ hC]; exact (mkI I nT n2 m₁ m₂ hC).cOff_ge _
theorem cb_top {i : ℕ} (hi : i < I.K) :
    (mkI I nT n2 m₁ m₂ hC).toA.cbase i + I.cSp i ≤ (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  have := (mkI I nT n2 m₁ m₂ hC).cOff_mono hi
  show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 + I.cSp i ≤ _
  exact this
theorem lay_le : I.zb + I.nX + 3 * (n2 + m₁ + m₂) + 3 * (nV I (n2 + m₁ + m₂) + n2) + 3 * nV I (n2 + m₁ + m₂) +
    3 * nV I (n2 + m₁ + m₂) + 3 * nBA I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  have := zone_top I nT n2 m₁ m₂ hC
  unfold aQb aWb aD1 aW1 aD2 at this; omega
theorem xout_mkI : (mkI I nT n2 m₁ m₂ hC).toR.xout = I.zb := rfl
theorem nX_mkI : (mkI I nT n2 m₁ m₂ hC).toR.nX = I.nX := rfl
theorem src_mkI : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
theorem nB_mkI (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.nB c = 3 * (n2 + m₁ + m₂) := rfl
theorem due_mkI : (mkI I nT n2 m₁ m₂ hC).toA.due = due I.P0 := rfl
theorem tj_mkI (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.tj c = tj I.P0 I.K c := rfl
theorem xl_mkI (c i : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.xl c i = xl I.P0 I.K c i := rfl
theorem cCE_mkI (i : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cCE i = I.cCE i := rfl
theorem cCB_mkI (i : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cCB i = I.cCB i := rfl
theorem L_mkI : (mkI I nT n2 m₁ m₂ hC).toA.L = I.K := rfl
theorem SpP_mkI : (mkI I nT n2 m₁ m₂ hC).toA.baseP + (mkI I nT n2 m₁ m₂ hC).toA.SpP = I.SpP := by
  show 0 + I.SpP = I.SpP; omega
theorem sbP_mkI : (mkI I nT n2 m₁ m₂ hC).toA.sbP + 990 = I.zb := rfl
theorem csb_mkI (i : ℕ) : (mkI I nT n2 m₁ m₂ hC).toA.csb i + 990 = (mkI I nT n2 m₁ m₂ hC).toA.cbase i := rfl
theorem zb_le_top : I.zb ≤ (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  have := (mkI I nT n2 m₁ m₂ hC).cOff_ge I.K
  have e : (mkI I nT n2 m₁ m₂ hC).zb = I.zb := rfl
  omega
variable {I nT n2 m₁ m₂}
theorem cA_top (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, g.addr i < (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  intro g hg i
  have hT := lay_le I nT n2 m₁ m₂ hC
  have hx := h.hxn
  have hE := nEo_le I n2 m₁ m₂ c
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · unfold aD2 at h1; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb; omega
  · have hn := n1_le I nT n2 m₁ m₂ c
    unfold n1 at hn
    rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · unfold aW1 aD2 at h1; omega
    · unfold aD1 aW1 aD2 at h1; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb; omega
theorem cC_top (hsp : ∀ i, 3 * nT i + 3 * (m₁ + m₂) ≤ I.cSp i) (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cC c, ∀ i, g.addr i < (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  rw [cC_eq]
  intro g hg i
  have hT := lay_le I nT n2 m₁ m₂ hC
  have ht := tj_lt hC h c
  have hb := cb_top I nT n2 m₁ m₂ hC ht
  have hs := hsp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e] at hg
  rcases CircC.addr_cCc _ _ _ _ _ _ _ g hg i with h1 | h1 | h1
  · omega
  · unfold aD2 at h1; omega
  · omega
theorem cB_top (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cB c, ∀ i, g.addr i < (mkI I nT n2 m₁ m₂ hC).cOff I.K := by
  rw [cB_eq]
  intro g hg i
  have hL := bsl hC h c
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hZ := zone_top I nT n2 m₁ m₂ hC
  have hT := lay_le I nT n2 m₁ m₂ hC
  have ht := tj_lt hC h c
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  rcases CircBS.addr_cBs _ _ _ _ _ _ _ _ _ _ _ _ hL.hS hL.hnT hL.hrz hL.hTs g hg i with ⟨j, -, h1⟩ | h1 | h1 | h1
  · revert h1
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [CircBS.blk_zero]; intro h1; omega
    · simp only [CircBS.blk_succ]; intro h1
      have hj := xs_lt hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c _ (List.get_mem _ j)
      exact lt_of_lt_of_le h1 (cb_top I nT n2 m₁ m₂ hC hj)
  · omega
  · omega
  · have := cb_top I nT n2 m₁ m₂ hC ht
    have e : (mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) =
      I.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) := rfl
    omega
end addr
section inst
variable {N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem rh : RHy (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) :=
  rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)
include h in
theorem mS_pos : 1 ≤ mS lam := by unfold mS; omega
theorem sh : SH (hJ hX hC h).toA (hJ hX hC h).toR (2 ^ 1140) (budP w N lam) ((hJ hX hC h).cOff (KK N lam)) := by
  have eJ : hJ hX hC h = mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC := rfl
  have eK : KK N lam = (bI hX hC h).K := rfl
  rw [eJ, eK]
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  have hok := cok_all (I := bI hX hC h) (nT := nTv N lam) (n2 := n2v N lam) (m₁ := mS lam) (m₂ := mS lam) hC
    (rh hX hC h) (lt_of_lt_of_le (by norm_num) (w990 h).le) (fA_lt hX hC h) (fB_lt hX hC h) (fC_lt h)
  have hT := lay_le (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
  have hm := mS_pos h
  refine
    { hw := lt_of_lt_of_le (by norm_num : (1024 : ℕ) < 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) (by have := w_ge h; omega))
      hL := by rw [L_mkI]; show KK N lam < 2 ^ w; omega
      hBm := fun c c' hc => budP_mono w N lam hc
      hBM := fun c => budP_lt w N lam c
      hCP := fun c => le_rfl
      hCX := fun c => le_rfl
      hCB := fun c => le_rfl
      hcC := fun i _ => le_rfl
      hCL := cCL_lt h 0
      hcCE := fun i _ => cCB_lt h i
      hcCB := fun i _ => cCB_lt h i
      htj := fun c => tj_lt hC (rh hX hC h) c
      hnX := NP_lt h
      hnB := fun c => by
        rw [nB_mkI]
        have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; unfold EE at h1; omega
      hA := fun c => (hok c).1
      hB := fun c => (hok c).2.1
      hC := fun c => (hok c).2.2
      sP := ?_
      ssb := ?_
      scb := fun i hi => cb_top (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC hi
      scs := fun i hi => by
        have := cb_top (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC hi
        rw [csb_mkI]; exact le_trans (Nat.le_add_right _ _) this
      sX := ?_
      sB := fun c => ?_
      sA := cA_top hC (rh hX hC h)
      sBc := cB_top hC (rh hX hC h)
      sC := cC_top hC (fun i => by show _ ≤ cSpv N lam i; unfold cSpv; omega) (rh hX hC h) }
  · rw [SpP_mkI]; have := zb_le_top (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    unfold IPar.zb at this; omega
  · rw [sbP_mkI]; exact zb_le_top (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
  · rw [xout_mkI, nX_mkI]; omega
  · have : n2v N lam + mS lam + mS lam ≤ nV (bI hX hC h) (n2v N lam + mS lam + mS lam) := by
      unfold nV; exact Nat.le_add_left _ _
    rw [src_mkI, nB_mkI]; omega
end inst
theorem Xs_le (a : APar w) (p : RPar w) (c t : ℕ) (hx : ∀ i, p.xl c i = true → i ≤ t) :
    Xs a p c 0 ≤ ∑ i ∈ Finset.range (t + 1), (990 + p.cCE i) := by
  unfold Xs
  calc (∑ i ∈ Finset.Ico 0 a.L, if p.xl c i = true then 990 + p.cCE i else 0)
        ≤ ∑ i ∈ Finset.Ico 0 a.L, if i ≤ t then 990 + p.cCE i else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hxi : p.xl c i = true
          · rw [if_pos hxi, if_pos (hx i hxi)]
          · rw [if_neg hxi]; exact Nat.zero_le _
    _ = ∑ i ∈ (Finset.Ico 0 a.L).filter (· ≤ t), (990 + p.cCE i) := (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ Finset.range (t + 1), (990 + p.cCE i) := by
          refine Finset.sum_le_sum_of_subset fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
section rb
variable {N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem Rb_le (c : ℕ) (hd : due (2 ^ l0 lam) c = true) :
    Rb (hJ hX hC h).toA (hJ hX hC h).toR c ≤ HCost.rbR (bI hX hC h) N lam (tj (2 ^ l0 lam) (KK N lam) c) := by
  have eJ : hJ hX hC h = mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC := rfl
  rw [eJ]
  have hP : (bI hX hC h).P0 = 2 ^ l0 lam := rfl
  have hKe : (bI hX hC h).K = KK N lam := rfl
  have hd' : (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.due c = true := by
    rw [due_mkI, hP]; exact hd
  have et : (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.tj c = tj (2 ^ l0 lam) (KK N lam) c := by
    rw [tj_mkI, hP, hKe]
  unfold Rb; rw [if_pos hd']
  unfold HStep.R10 HStep.R14 HStep.R19 HStep.R21 HStep.R24 HStep.R26
  have a := (cA_props (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC c).2.2.2
  have cc := (cC_props (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC c).2.2.2
  have b := HAmort.cB_costT hC (rh hX hC h) c
  have x := Xs_le (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA
    (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR c (tj (2 ^ l0 lam) (KK N lam) c)
    (fun i hi => by rw [xl_mkI, hP, hKe] at hi; exact HAmort.xl_le_tj _ _ c i hi)
  have hE : ∀ i, (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.cCE i = cCBv N lam i := fun i => by
    rw [cCE_mkI]; rfl
  have hB : ∀ i, (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.cCB i = cCBv N lam i := fun i => by
    rw [cCB_mkI]; rfl
  simp only [hE] at x
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at x
  rw [et] at b ⊢
  rw [hB, nX_mkI, nB_mkI]
  have eX : (bI hX hC h).nX = NPv N lam := rfl
  rw [eX]
  unfold HCost.rbR EE
  omega
theorem Rb_gR (c : ℕ) :
    (Rb (hJ hX hC h).toA (hJ hX hC h).toR c : ℝ) ≤ HCost.gR (bI hX hC h) N lam c := by
  unfold HCost.gR
  by_cases hd : due (2 ^ l0 lam) c = true
  · rw [if_pos hd]; exact_mod_cast Rb_le hX hC h c hd
  · rw [if_neg hd]
    have eJ : hJ hX hC h = mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC := rfl
    have hP : (bI hX hC h).P0 = 2 ^ l0 lam := rfl
    rw [eJ]; unfold Rb; rw [due_mkI, hP, if_neg hd]; simp
theorem Rb_one : Rb (hJ hX hC h).toA (hJ hX hC h).toR (1 % MM w) = 0 := by
  have eJ : hJ hX hC h = mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC := rfl
  have hw := w990 h
  have h1 : 1 % MM w = 1 := Nat.mod_eq_of_lt (by unfold MM; nlinarith)
  have hP : (bI hX hC h).P0 = 2 ^ l0 lam := rfl
  have hl : 1 < 2 ^ l0 lam := Nat.one_lt_two_pow (by unfold l0; omega)
  have : due (2 ^ l0 lam) 1 = false := by
    unfold due; simp only [decide_eq_false_iff_not, not_and]; intro _; rw [Nat.mod_eq_of_lt hl]; omega
  rw [eJ]; unfold Rb; rw [h1, due_mkI, hP, this]; simp
theorem acc_eq : 1980 + (hJ hX hC h).toA.L * Wl (2 ^ 1140) = HCost.accA N lam := by
  have eJ : hJ hX hC h = mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC := rfl
  have hK : (bI hX hC h).K = KK N lam := rfl
  unfold Wl HCost.accA; rw [eJ, L_mkI, hK]
end rb
theorem cost_bound {N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
    (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (fuel : ℕ) :
    CostBound N (oramM (withR (hJ hX hC h).toA (hJ hX hC h).toR)) fuel (Headline.costBound N lam)
      (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) := by
  intro O A T hist hh
  have H := sh hX hC h
  have hN1 : N + 1 < 2 ^ w := by have := h.hNw; have := h.hN; omega
  obtain ⟨h1, h2⟩ := cost_disp H hN1
    (fun j => 1980 + (hJ hX hC h).toA.L * Wl (2 ^ 1140) + Rb (hJ hX hC h).toA (hJ hX hC h).toR ((j + 1) % MM w))
    (fun j => le_rfl) fuel O A T hist hh
  refine ⟨?_, fun x hx e he => lt_of_lt_of_le (h2 x hx e he) (HCost.top_le hX hC h ht)⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [realRun, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hh
    subst hh; simp [Headline.costBound]
  · rw [Rb_one hX hC h, acc_eq hX hC h] at h1
    have hc : ((hist.map fun x => x.2.length).sum : ℝ) = (((hist.map fun x => x.2.length).sum : ℕ) : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [hc]
    have h1' : (((hist.map fun x => x.2.length).sum : ℕ) : ℝ) ≤ (HCost.accA N lam : ℝ) +
        ∑ j ∈ Finset.range T, ((HCost.accA N lam : ℝ) + (Rb (hJ hX hC h).toA (hJ hX hC h).toR ((j + 1) % MM w) : ℝ)) +
        (budP w N lam T : ℝ) := by rw [Nat.add_zero] at h1; exact_mod_cast h1
    have hs : ∑ j ∈ Finset.range T, ((HCost.accA N lam : ℝ) + (Rb (hJ hX hC h).toA (hJ hX hC h).toR ((j + 1) % MM w) : ℝ)) ≤
        ∑ j ∈ Finset.range T, ((HCost.accA N lam : ℝ) + HCost.gR (bI hX hC h) N lam ((j + 1) % MM w)) :=
      Finset.sum_le_sum fun j _ => by linarith [Rb_gR hX hC h ((j + 1) % MM w)]
    have hb : (budP w N lam T : ℝ) ≤ 2 ^ 1121 * (xx lam : ℝ) ^ 9 * (T + 1) := by
      exact_mod_cast HCost.budP_le h ht T T le_rfl
    have hm := HCost.cost_main h ht (bI hX hC h) rfl rfl (MM w) (by unfold MM; positivity) T hT
    have e : Headline.costBound N lam T = 2 ^ 1200 * (T : ℝ) * ((Nat.clog 2 N : ℝ) +
        (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 + (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1) := rfl
    rw [e]
    linarith
theorem cost_conj (hX : CombXAStmt) (hC : AccC) (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w)
    (hlam : 2 ^ 16 ≤ lam) (hx : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16)
    (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) (hL : 2 ^ 50 < Nat.clog 2 N + 1) (fuel : ℕ) :
    CostBound N (oramM (withR (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toA (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toR))
      fuel (Headline.costBound N lam) (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) :=
  cost_bound hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩ ht fuel
end Headline.HCB
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud
  Headline.HSched Headline.Access Headline.Rebuild Headline.HStep Headline.HRun
open Headline Headline.HCB

variable {w : ℕ}

theorem solution (hX : CombXAStmt) (hC : AccC) (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w)
    (hlam : 2 ^ 16 ≤ lam) (hx : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16)
    (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) (hL : 2 ^ 50 < Nat.clog 2 N + 1) (fuel : ℕ) :
    CostBound N (oramM (withR (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toA (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toR))
      fuel (Headline.costBound N lam) (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) :=
  @Headline.HCB.cost_conj hX hC w N lam hN hNw hlam hx ht hw hL fuel
