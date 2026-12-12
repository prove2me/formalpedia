-- Prove2me | solution 1 for OptORAM.optorama_hyb
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.234573+00:00
-- url     : https://prove2.me/submissions/c7ee4402-eb64-4441-b961-54e024a96940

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
variable {w : ℕ}
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)
end OblivRAMLib
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)
theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _
theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
end Basic
section GateOf
variable {W : Type} [Inhabited W]
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]
theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
end GateOf
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit Finset
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]
theorem passC_spec : ∀ (gs : List (CG W)), (gs.map CG.t).Nodup →
    (∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) → ∀ mem : ℕ → W,
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | g :: gs, hT, hS, mem => by
    rw [List.map_cons, List.nodup_cons] at hT
    have ih := passC_spec gs hT.2 (fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))
      (Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)))
    rw [runD_passC_cons, runD_cellC]
    constructor
    · intro a ha
      have ha1 : a ≠ g.t := fun e => ha (by simp [e])
      have ha2 : a ∉ gs.map CG.t := fun h => ha (List.mem_cons_of_mem _ h)
      rw [ih.1 a ha2, Function.update_apply, if_neg ha1]
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [ih.1 h.t hT.1, Function.update_apply, if_pos rfl]
      · rw [ih.2 h hh]
        have hne : h.t ≠ g.t := fun e => hT.1 (e ▸ List.mem_map_of_mem hh)
        rw [Function.update_apply, if_neg hne]
        congr 1
        refine List.map_congr_left (fun a ha => ?_)
        rw [Function.update_apply, if_neg]
        intro e; subst e
        exact hS g (by simp) h (by simp [hh]) ha
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
end Pass
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit Circ
theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
end PerfORAM
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
open OblivCircuit OptCompactLib
theorem tapeNE {W : Type} : ∀ c : Circuit W, Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => let ⟨t⟩ := tapeNE c; ⟨(⟨0, g.m_pos⟩, t)⟩
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
open OblivCircuit OptCompactLib
theorem decElem_encElem' (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
end Headline.CircA1
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)
theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem region_cases {s n : ℕ} (S a : ℕ) (h : S ≤ a ∧ a < S + s * n) :
    ∃ (i : Fin n) (j : Fin s), a = S + s * i + j := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  refine ⟨⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩,
    ⟨(a - S) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have := Nat.div_add_mod (a - S) s
  simp only; omega
theorem readRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) :
    readRecs w s n S (writeRecs mem S y) = y := by
  funext i j; exact writeRecs_apply_in mem S y i j
noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem
theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp
theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl
theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..
end PerfORAM
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)
theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]
theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m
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
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
theorem map_range_getD {β : Type} (A : List ℕ) (f : ℕ → β) :
    A.map f = (List.range A.length).map (fun j => f (A.getD j 0)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem gC_spec (A : List ℕ) (W : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (gC A W) mem x = mem x) ∧
      arr (runD (gC A W) mem) W A.length = A.map (fun b => nrm (entAt mem b 0)) := by
  set gs := (List.range (3 * A.length)).map (gG (w := w) A W)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (gG (w := w) A W b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [gG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr, map_range_getD A]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (gG A W (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [gG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
theorem ofNat1_ne (hw : 1 ≤ w) : (Word.ofNat w 1 : OblivRAM.Word w) ≠ OblivRAM.Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem dec_nrm (hw : 1 ≤ w) (e : Ent w) : decElem (nrm e) = decElem e :=
  CircA1.decElem_encElem' hw _
theorem mk_nrm (hw : 1 ≤ w) (e : Ent w) : mkW (nrm e 0) = (decElem (nrm e)).isSome := by
  rw [dec_nrm hw]
  unfold nrm
  cases decElem e with
  | none =>
    simp only [encElem, mkW, Option.isSome_none]
    exact decide_eq_false fun h => ofNat1_ne hw h.symm
  | some kv => simp [encElem, mkW]
theorem runD_prune {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (mem : Mem w) :
    runD (PerfORAM.prune c) mem = runD c mem := by
  have hp : (PerfORAM.prune c).Deterministic := fun g hg => hc g (PerfORAM.mem_prune hg)
  have h1 : PerfORAM.RunD c mem = PMF.pure (runD c mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD c hc t mem
  have h2 : PerfORAM.RunD (PerfORAM.prune c) mem = PMF.pure (runD (PerfORAM.prune c) mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD _ hp t mem
  have h3 := PerfORAM.RunD_prune c mem
  rw [h1, h2] at h3
  have := (PMF.mem_support_pure_iff (runD c mem) (runD (PerfORAM.prune c) mem)).1
    (by rw [← h3]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  exact this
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
theorem cmpK_run (hC : PerfORAM.CompactStmt) (S W Q : ℕ) (h : CmpH (w := w) S W Q) :
    ∃ σ : (Fin S → Bool) → Equiv.Perm (Fin S),
      (∀ x : Fin S → Rec w 3, OptCompact.IsTightCompaction (fun r => mkW (OptCompact.header (by norm_num) r)) x
        (x ∘ σ (fun i => mkW (OptCompact.header (by norm_num) (x i))))) ∧
      ∀ mem : Mem w, (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * 3 * S → mem a = OblivRAM.Word.zero w) →
        runD (cmpK hC S W Q) mem = PerfORAM.writeRecs mem W (readRecs w 3 S W mem ∘
          σ (fun i => mkW (OptCompact.header (by norm_num) (readRecs w 3 S W mem i)))) := by
  have hs := Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
  obtain ⟨hd, -, -, -, σ, hT, hr⟩ := hs
  refine ⟨σ, hT, fun mem hz => ?_⟩
  unfold cmpK
  rw [dif_pos h, runD_prune hd]
  obtain ⟨t⟩ := CircC.tapeNE (Classical.choose
    (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2))
  rw [← run_eq_runD _ hd t mem]
  exact hr mem t hz
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem runD_fill (lo len : ℕ) (mem : Mem w) :
    runD (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivRAM.Word.zero w else mem a := by
  obtain ⟨t⟩ := CircC.tapeNE (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w))
  rw [← run_eq_runD _ (PerfORAM.Circ.fillC_det _ _ _) t mem]
  exact PerfORAM.Circ.run_fillC lo _ len t mem
theorem arr_get {m : Mem w} {d n : ℕ} {l : List (Ent w)} (h : arr m d n = l) (j : ℕ) (hj : j < n) :
    entAt m d j = l[j]'(by rw [← h, arr_length]; exact hj) := by
  have := List.getElem_of_eq h (by rw [arr_length]; exact hj)
  simpa [arr] using this
theorem gC_at (A : List ℕ) (W : ℕ) (mem : Mem w) (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b)
    (j : ℕ) (hj : j < A.length) : entAt (runD (gC A W) mem) W j = nrm (entAt mem (A.getD j 0) 0) := by
  rw [arr_get (gC_spec A W mem hA).2 j hj, List.getElem_map, List.getD_eq_getElem _ _ hj]
theorem cpA_getD (W k j : ℕ) (hj : j < k) : (cpA W k).getD j 0 = W + 3 * j := by
  rw [List.getD_eq_getElem _ _ (by rw [cpA_length]; exact hj)]; simp [cpA]
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
def trP {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) : Perm (Fin B) where
  toFun j := if hj : j.val < R then ⟨(θ ⟨j.val, by omega⟩).val, by
      have := (h ⟨j.val, by omega⟩).1 hj; have := j.2; omega⟩ else j
  invFun j := if hj : j.val < R then ⟨(θ.symm ⟨j.val, by omega⟩).val, by
      have h1 := h (θ.symm ⟨j.val, by omega⟩)
      rw [Equiv.apply_symm_apply] at h1
      have := h1.2 hj; have := j.2; omega⟩ else j
  left_inv j := by
    by_cases hj : j.val < R
    · have h1 : (θ ⟨j.val, by omega⟩).val < R := (h _).1 hj
      simp only [dif_pos hj, dif_pos h1]
      apply Fin.ext
      simp only
      have : (⟨(θ ⟨j.val, by omega⟩).val, by omega⟩ : Fin A) = θ ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [dif_neg hj]
  right_inv j := by
    by_cases hj : j.val < R
    · have h1 : (θ.symm ⟨j.val, by omega⟩).val < R := by
        have h2 := h (θ.symm ⟨j.val, by omega⟩)
        rw [Equiv.apply_symm_apply] at h2; exact h2.2 hj
      simp only [dif_pos hj, dif_pos h1]
      apply Fin.ext
      simp only
      have : (⟨(θ.symm ⟨j.val, by omega⟩).val, by omega⟩ : Fin A) = θ.symm ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [dif_neg hj]
theorem trP_val {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) (j : Fin B) : (trP θ h hA hB j).val = if hj : j.val < R then (θ ⟨j.val, by omega⟩).val else j.val := by
  show (if hj : j.val < R then _ else j).val = _
  split_ifs <;> rfl
theorem trP_lt {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) (j : Fin B) : j.val < R ↔ (trP θ h hA hB j).val < R := by
  rw [trP_val]
  split_ifs with hj
  · exact ⟨fun _ => (h _).1 hj, fun _ => hj⟩
  · exact Iff.rfl
theorem inv_lt {A R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) :
    ∀ i : Fin A, i.val < R ↔ (θ⁻¹ i).val < R := by
  intro i
  have := h (θ⁻¹ i)
  rw [show θ (θ⁻¹ i) = i from θ.apply_symm_apply i] at this
  exact this.symm
theorem fix_lt {T R : ℕ} (ρ : Perm (Fin T)) (hf : ∀ j : Fin T, R ≤ j.val → ρ j = j) :
    ∀ i : Fin T, i.val < R ↔ (ρ i).val < R := by
  intro i
  constructor
  · intro hi
    by_contra hc
    have h1 := hf (ρ i) (by omega)
    have h2 : ρ i = i := ρ.injective h1
    rw [h2] at hc; exact hc hi
  · intro hi
    by_contra hc
    rw [hf i (by omega)] at hi; exact hc hi
section marks
variable (mark : α → Bool)
theorem count_perm {S : ℕ} (x : Fin S → α) (π : Perm (Fin S)) :
    (Finset.univ.filter fun i => mark ((x ∘ π) i) = true).card =
      (Finset.univ.filter fun i => mark (x i) = true).card := by
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hi ⊢; exact hi
  · intro i _ j _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
    simpa using hj
theorem pre_iff {S R : ℕ} (y : Fin S → α)
    (ht : ∀ i j : Fin S, i ≤ j → mark (y j) = true → mark (y i) = true)
    (hc : (Finset.univ.filter fun i => mark (y i) = true).card = R) (j : Fin S) :
    mark (y j) = true ↔ j.val < R := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i => mark (y i) = true := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht i j hi hj
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic, hc] at this
    omega
  · intro hj
    by_contra hn
    have hsub : (Finset.univ.filter fun i => mark (y i) = true) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      exact hn (ht j i (not_lt.1 hij) hi)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hc] at this
    omega
end marks
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
def cmpT (y : Fin S → α) : Fin T → α :=
  fun j => if h : j.val < S then y (σc (fun i => mark (y i)) ⟨j.val, h⟩) else z
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
def gMul (u : Fin T → α) (ρ₀ : Gs mark u) : Gs mark u ≃ Gs mark u where
  toFun ρ := ⟨ρ₀.1 * ρ.1, fun i hi => by rw [Perm.mul_apply, ρ.2 i hi, ρ₀.2 i hi]⟩
  invFun ρ := ⟨ρ₀.1⁻¹ * ρ.1, fun i hi => by
    rw [Perm.mul_apply, ρ.2 i hi]
    have := ρ₀.2 i hi
    rw [Perm.inv_eq_iff_eq]; exact this.symm⟩
  left_inv ρ := by apply Subtype.ext; simp
  right_inv ρ := by apply Subtype.ext; simp
variable (x : Fin S → α)
  (hT : ∀ y : Fin S → α, ∀ i j : Fin S, i ≤ j → mark (y (σc (fun k => mark (y k)) j)) = true →
    mark (y (σc (fun k => mark (y k)) i)) = true)
  (hz : mark z = false) (hd : ∀ i, mark (x i) = false → x i = z)
include hT in
theorem mark_cmp (π : Perm (Fin S)) (j : Fin S) :
    mark ((x ∘ π) (σc (fun k => mark ((x ∘ π) k)) j)) = true ↔ j.val < nR mark x := by
  apply pre_iff mark (fun j => (x ∘ π) (σc (fun k => mark ((x ∘ π) k)) j)) (hT (x ∘ π))
  exact (count_perm mark (x ∘ π) (σc (fun k => mark ((x ∘ π) k)))).trans (count_perm mark x π)
theorem nR_le (hR : nR mark x ≤ T) : nR mark x ≤ S := by
  unfold nR
  exact (Finset.card_filter_le _ _).trans (by simp)
include hT hz hd in
theorem cmpT_mark (hR : nR mark x ≤ T) (j : Fin T) : mark (cmpT mark z σc x j) = true ↔ j.val < nR mark x := by
  unfold cmpT
  split_ifs with h
  · have := mark_cmp mark σc x hT 1 ⟨j.val, h⟩
    simpa using this
  · rw [hz]
    have := nR_le mark x hR
    constructor
    · intro h; cases h
    · intro h'; omega
def phi (h : Perm (Fin S)) (π : Perm (Fin S)) : Perm (Fin S) :=
  π * (σc (fun k => mark ((x ∘ π) k)) * (h * (σc (fun k => mark ((x ∘ π) k)))⁻¹))
include hT in
theorem phi_marks (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x)
    (π : Perm (Fin S)) :
    (fun k => mark ((x ∘ phi mark σc x h π) k)) = fun k => mark ((x ∘ π) k) := by
  funext k
  have e : (x ∘ phi mark σc x h π) k = (x ∘ π) (σc (fun k => mark ((x ∘ π) k))
      (h ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k))) := by
    simp only [phi, Function.comp, Perm.mul_apply]
  rw [e]
  have h1 := mark_cmp mark σc x hT π (h ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k))
  have h2 := mark_cmp mark σc x hT π ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k)
  rw [show (σc (fun k => mark ((x ∘ π) k))) ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k) = k from
    Equiv.apply_symm_apply _ k] at h2
  have h3 := hh ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k)
  apply Bool.eq_iff_iff.2
  rw [h1, ← h3, ← h2]
include hT in
theorem phi_phi (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x)
    (π : Perm (Fin S)) : phi mark σc x h⁻¹ (phi mark σc x h π) = π := by
  have hm := phi_marks mark σc x hT h hh π
  unfold phi at hm ⊢
  rw [hm]
  simp [mul_assoc]
def phiE (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x) :
    Perm (Fin S) ≃ Perm (Fin S) where
  toFun := phi mark σc x h
  invFun := phi mark σc x h⁻¹
  left_inv π := phi_phi mark σc x hT h hh π
  right_inv π := by
    have := phi_phi mark σc x hT h⁻¹ (inv_lt h hh) π
    rwa [inv_inv] at this
include hT hz hd in
theorem u0_fix (hR : nR mark x ≤ T) (ρ : Gs mark (cmpT (T := T) mark z σc x)) :
    ∀ j : Fin T, nR mark x ≤ j.val → ρ.1 j = j := by
  intro j hj
  apply ρ.2
  have := cmpT_mark mark z σc x hT hz hd hR j
  cases h : mark (cmpT mark z σc x j)
  · rfl
  · rw [h] at this; have := this.1 rfl; omega
include hT hz hd in
theorem inv_step (hR : nR mark x ≤ T) (ρ : Gs mark (cmpT (T := T) mark z σc x)) :
    (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π) ∘ ρ.1) =
      (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) := by
  have hf := u0_fix mark z σc x hT hz hd hR ρ
  have hρ := fix_lt ρ.1 hf
  have hRS := nR_le mark x hR
  set h : Perm (Fin S) := trP ρ.1 hρ hR hRS
  have hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x := trP_lt ρ.1 hρ hR hRS
  have key : ∀ π, cmpT (T := T) mark z σc (x ∘ phiE mark σc x hT h hh π) = cmpT mark z σc (x ∘ π) ∘ ρ.1 := by
    intro π
    funext j
    have hm := phi_marks mark σc x hT h hh π
    have ev : ∀ i, (x ∘ ⇑(phi mark σc x h π)) (σc (fun k => mark ((x ∘ π) k)) i) =
        (x ∘ π) (σc (fun k => mark ((x ∘ π) k)) (h i)) := by
      intro i
      simp only [phi, Function.comp_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    show cmpT (T := T) mark z σc (x ∘ phi mark σc x h π) j = cmpT mark z σc (x ∘ π) (ρ.1 j)
    unfold cmpT
    by_cases hjR : j.val < nR mark x
    · have h1 : (ρ.1 j).val < nR mark x := (hρ j).1 hjR
      rw [dif_pos (by omega), dif_pos (by omega), hm, ev]
      congr 2
      apply Fin.ext
      rw [trP_val, dif_pos hjR]
    · rw [hf j (by omega)]
      by_cases hjS : j.val < S
      · rw [dif_pos hjS, dif_pos hjS, hm, ev]
        have e : h ⟨j.val, hjS⟩ = ⟨j.val, hjS⟩ := by
          apply Fin.ext; rw [trP_val, dif_neg hjR]
        rw [e]
      · rw [dif_neg hjS, dif_neg hjS]
  rw [show (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π) ∘ ρ.1) =
    (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) ∘ phiE mark σc x hT h hh from
      funext fun π => (key π).symm]
  exact PerfORAM.map_uniform_equiv _ _
include hT hz hd in
theorem orbit (hR : nR mark x ≤ T) (π : Perm (Fin S)) :
    ∃ ρ : Gs mark (cmpT (T := T) mark z σc x), cmpT (T := T) mark z σc (x ∘ π) = cmpT mark z σc x ∘ ρ.1 := by
  have hRS := nR_le mark x hR
  set σ₀ := σc (fun k => mark (x k))
  set σ := σc (fun k => mark ((x ∘ π) k))
  set θ : Perm (Fin S) := σ₀⁻¹ * (π * σ)
  have h0 : ∀ j : Fin S, mark (x (σ₀ j)) = true ↔ j.val < nR mark x := by
    intro j; have := mark_cmp mark σc x hT 1 j; simpa using this
  have hθ : ∀ i : Fin S, i.val < nR mark x ↔ (θ i).val < nR mark x := by
    intro i
    rw [← mark_cmp mark σc x hT π i, ← h0]
    simp [θ, Function.comp]
    rfl
  have hcmp : ∀ j : Fin S, (x ∘ π) (σ j) = x (σ₀ (θ j)) := by
    intro j; simp [θ, Function.comp]
  refine ⟨⟨trP θ hθ hRS hR, fun i hi => ?_⟩, ?_⟩
  · apply Fin.ext
    rw [trP_val]
    have : ¬ i.val < nR mark x := by
      intro h'
      have := (cmpT_mark mark z σc x hT hz hd hR i).2 h'
      rw [hi] at this; cases this
    rw [dif_neg this]
  · funext j
    simp only [Function.comp]
    unfold cmpT
    by_cases hjR : j.val < nR mark x
    · have hv : (trP (B := T) θ hθ hRS hR j).val = (θ ⟨j.val, by omega⟩).val := by rw [trP_val, dif_pos hjR]
      rw [dif_pos (by omega), dif_pos (by rw [hv]; exact (θ _).2)]
      rw [hcmp]
      congr 2
      exact Fin.ext hv.symm
    · have hv : (trP (B := T) θ hθ hRS hR j) = j := by apply Fin.ext; rw [trP_val, dif_neg hjR]
      rw [hv]
      by_cases hjS : j.val < S
      · rw [dif_pos hjS, dif_pos hjS]
        have m1 : mark ((x ∘ π) (σ ⟨j.val, hjS⟩)) = false := by
          cases h : mark ((x ∘ π) (σ ⟨j.val, hjS⟩))
          · rfl
          · have := (mark_cmp mark σc x hT π _).1 h; exact absurd this hjR
        have m2 : mark (x (σ₀ ⟨j.val, hjS⟩)) = false := by
          cases h : mark (x (σ₀ ⟨j.val, hjS⟩))
          · rfl
          · have := (h0 _).1 h; exact absurd this hjR
        have e1 : (x ∘ π) (σ ⟨j.val, hjS⟩) = z := hd _ m1
        have e2 : x (σ₀ ⟨j.val, hjS⟩) = z := hd _ m2
        exact e1.trans e2.symm
      · rw [dif_neg hjS, dif_neg hjS]
include hT hz hd in
theorem exch (hR : nR mark x ≤ T) :
    (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) =
      (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x))).map
        (fun ρ => cmpT mark z σc x ∘ ρ.1) := by
  set u₀ := cmpT (T := T) mark z σc x
  set F := fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)
  have hb : (PMF.uniformOfFintype (Perm (Fin S))).map F =
      (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
        (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1) := by
    have : ∀ ρ : Gs mark u₀, (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1) =
        (PMF.uniformOfFintype (Perm (Fin S))).map F := fun ρ => inv_step mark z σc x hT hz hd hR ρ
    rw [show (fun ρ : Gs mark u₀ => (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1)) =
      fun _ => (PMF.uniformOfFintype (Perm (Fin S))).map F from funext this, PMF.bind_const]
  have hc : ∀ π : Perm (Fin S), ((PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (F π ∘ ρ.1)) = (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ => PMF.pure (u₀ ∘ ρ.1) := by
    intro π
    obtain ⟨ρ₀, hρ₀⟩ := orbit mark z σc x hT hz hd hR π
    have e : (fun ρ : Gs mark u₀ => PMF.pure (F π ∘ ρ.1)) =
        (fun ρ : Gs mark u₀ => PMF.pure (u₀ ∘ ρ.1)) ∘ gMul mark u₀ ρ₀ := by
      funext ρ
      simp only [Function.comp, gMul, Equiv.coe_fn_mk, F]
      rw [hρ₀]; rfl
    rw [e]
    exact PerfORAM.map_uniform_equiv (gMul mark u₀ ρ₀) (fun ρ : Gs mark u₀ => u₀ ∘ ρ.1)
  rw [hb]
  have e1 : (fun ρ : Gs mark u₀ => (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1)) =
      fun ρ => (PMF.uniformOfFintype (Perm (Fin S))).bind (fun π => PMF.pure (F π ∘ ρ.1)) := rfl
  rw [e1, PMF.bind_comm, show (fun π : Perm (Fin S) => (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (F π ∘ ρ.1)) = fun _ => (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (u₀ ∘ ρ.1) from funext hc, PMF.bind_const]
  rfl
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
def zW (Q B : ℕ) (mem : ℕ → Word w) : ℕ → Word w :=
  fun a => if Q ≤ a ∧ a < Q + B then Word.zero w else mem a
theorem renP_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (t : (renP c0 (s * n) B S Q h).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (a : ℕ) (ha : ¬ (Q ≤ a ∧ a < Q + B)) :
    (renP c0 (s * n) B S Q h).run t mem a = writeRecs mem S (OptShuffle.output c0
      (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) t)) (readRecs w s n S mem)) a := by
  have hinj := placeMap_inj (s * n) B S Q h
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  unfold writeRecs
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n)) t mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    unfold renP
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs (readRecs w s n S mem) := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [renP, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem uniform_map_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
  have : (Prod.snd : A × B → B) = Prod.fst ∘ Equiv.prodComm A B := rfl
  rw [this, map_uniform_equiv, uniform_map_fst]
theorem map_prod {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → β) :
    (PMF.uniformOfFintype (A × B)).map F =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => F (a, b) := by
  rw [uniform_prod_bind, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp]; rfl
theorem bind_prod {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → PMF β) :
    (PMF.uniformOfFintype (A × B)).bind F =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).bind fun b => F (a, b) := by
  rw [uniform_prod_bind, PMF.bind_bind]
  congr 1; funext a
  rw [PMF.bind_map]; rfl
theorem readRecs_zW (s n S Q B : ℕ) (mem : ℕ → Word w) (h : S + s * n ≤ Q ∨ Q + B ≤ S) :
    readRecs w s n S (zW Q B mem) = readRecs w s n S mem := by
  funext i j
  simp only [readRecs, zW]
  have hi := i.2; have hj := j.2
  have : s * i.val + j.val < s * n := by
    calc s * i.val + j.val < s * i.val + s := by omega
      _ = s * (i.val + 1) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left _ (by omega)
  rw [if_neg (by omega)]
theorem plc_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w) :
    RunD (plc c0 (s * n) B S Q) mem = (PMF.uniformOfFintype c0.Tape).map
      (fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))) := by
  unfold plc
  rw [dif_pos h, RunD_prune]
  set A := fillC Q B (Word.zero w)
  set Bc := renP c0 (s * n) B S Q h
  set G := fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))
  let φ : (A ++ (Bc ++ A)).Tape ≃ A.Tape × (c0.Tape × A.Tape) :=
    (tapeAppend A (Bc ++ A)).trans ((Equiv.refl _).prodCongr ((tapeAppend Bc A).trans
      (((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0)).prodCongr (Equiv.refl _))))
  have hrun : (fun t => Circuit.run (A ++ (Bc ++ A)) t mem) = (G ∘ Prod.fst ∘ Prod.snd) ∘ φ := by
    funext t
    rw [run_append, run_append, run_fillC, run_fillC]
    funext a
    simp only [Function.comp, G, φ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_fst, Prod.map_snd, id]
    by_cases ha : Q ≤ a ∧ a < Q + B
    · rw [if_pos ha]
      unfold writeRecs
      rw [dif_neg (by omega)]
      simp only [zW]; rw [if_pos ha]
    · rw [if_neg ha]
      have := renP_run c0 s n B S Q hs hB h ((tapeAppend Bc A) (tapeAppend A (Bc ++ A) t).2).1 (zW Q B mem)
        (fun a h1 h2 => by simp only [zW]; rw [if_pos ⟨h1, h2⟩]) a ha
      rw [readRecs_zW s n S Q B mem h] at this
      exact this
  unfold RunD
  rw [hrun, map_uniform_equiv, ← PMF.map_comp, ← PMF.map_comp, uniform_map_snd, uniform_map_fst]
section chain
open Headline.Exch
variable {R : Type} [DecidableEq R] (mark : R → Bool) (z : R) {k : ℕ} (ns : Fin k → ℕ) {T : ℕ}
  (σc : (Fin (∑ i, ns i) → Bool) → Perm (Fin (∑ i, ns i)))
  {Tm Tr : Type} [Fintype Tm] [Nonempty Tm] [Fintype Tr] [Nonempty Tr]
  (outM : Tm → (Fin (∑ i, ns i) → R) → (Fin (∑ i, ns i) → R)) (outR : Tr → (Fin T → R) → (Fin T → R))
  (x : Fin (∑ i, ns i) → R)
theorem chain
    (hT : ∀ y : Fin (∑ i, ns i) → R, ∀ i j : Fin (∑ i, ns i), i ≤ j →
      mark (y (σc (fun k => mark (y k)) j)) = true → mark (y (σc (fun k => mark (y k)) i)) = true)
    (hz : mark z = false) (hd : ∀ i, mark (x i) = false → x i = z) (hR : nR mark x ≤ T)
    (hM : (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).map
        (fun ω => outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
      (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π))
    (hRd : (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x) × Tr)).map
        (fun ω => outR ω.2 (cmpT mark z σc x ∘ ω.1.1)) =
      (PMF.uniformOfFintype (Perm (Fin T))).map (fun π : Perm (Fin T) => cmpT mark z σc x ∘ π)) :
    ((PMF.uniformOfFintype ((i : Fin k) → Perm (Fin (ns i)))).bind fun πs =>
      (PMF.uniformOfFintype Tm).bind fun tm => (PMF.uniformOfFintype Tr).map fun tr =>
        outR tr (cmpT mark z σc (outM tm (x ∘ OptShuffle.multiBlockPerm ns πs)))) =
      (PMF.uniformOfFintype (Perm (Fin T))).map (fun π : Perm (Fin T) => cmpT mark z σc x ∘ π) := by
  set K : (Fin (∑ i, ns i) → R) → PMF (Fin T → R) := fun x₁ =>
    (PMF.uniformOfFintype Tr).map fun tr => outR tr (cmpT mark z σc x₁)
  set K' : (Fin T → R) → PMF (Fin T → R) := fun u => (PMF.uniformOfFintype Tr).map fun tr => outR tr u
  calc _ = (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).bind
          (fun ω => K (outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1))) := by
        rw [bind_prod]
    _ = ((PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).map
          (fun ω => outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1))).bind K := by
        rw [PMF.bind_map]; rfl
    _ = ((PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map
          (fun π : Perm (Fin (∑ i, ns i)) => cmpT (T := T) mark z σc (x ∘ π))).bind K' := by
        rw [hM, PMF.bind_map, PMF.bind_map]; rfl
    _ = ((PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x))).map
          (fun ρ => cmpT mark z σc x ∘ ρ.1)).bind K' := by
        rw [exch mark z σc x hT hz hd hR]
    _ = (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x) × Tr)).map
          (fun ω => outR ω.2 (cmpT mark z σc x ∘ ω.1.1)) := by
        rw [PMF.bind_map, map_prod]; rfl
    _ = _ := hRd
end chain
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
theorem mkR_zR (hw : 1 ≤ w) : mkR (zR (w := w)) = false := by
  unfold mkR mkW zR OptCompact.header
  exact decide_eq_false fun h => ofNat1_ne hw h.symm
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
theorem adrL_getD (j : Fin (∑ i, ns i)) : (adrL ns bs).getD j 0 = adr ns bs j := by
  rw [List.getD_eq_getElem _ _ (by rw [adrL_length]; exact j.2)]
  simp [adrL]
def BDisj : Prop := ∀ i j : Fin k, i ≠ j → bs i + 3 * ns i ≤ bs j ∨ bs j + 3 * ns j ≤ bs i
theorem wB_aux (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs) :
    ∀ (l : List (Fin k)), l.Nodup →
      (∀ a, (∀ i ∈ l, a < bs i ∨ bs i + 3 * ns i ≤ a) →
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem a = mem a) ∧
      ∀ i ∈ l, ∀ (r : Fin (ns i)) (c : Fin 3),
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem (bs i + 3 * r + c) = y i r c := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons j l ih =>
    intro hnd
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2⟩ := ih hl
    refine ⟨fun a ha => ?_, fun i hi r c => ?_⟩
    · simp only [List.foldr_cons]
      rw [PerfORAM.writeRecs_apply_out _ _ _ _ (ha j (by simp))]
      exact h1 a fun i hi => ha i (by simp [hi])
    · simp only [List.foldr_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact PerfORAM.writeRecs_apply_in _ _ _ r c
      · have hne : i ≠ j := fun e => hj (e ▸ hi)
        have hr := r.2; have hc := c.2
        have hout : bs i + 3 * ↑r + ↑c < bs j ∨ bs j + 3 * ns j ≤ bs i + 3 * ↑r + ↑c := by
          rcases hD i j hne with h | h
          · left; nlinarith
          · right; omega
        rw [PerfORAM.writeRecs_apply_out _ _ _ _ hout]
        exact h2 i hi r c
theorem wB_in (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs)
    (i : Fin k) (r : Fin (ns i)) (c : Fin 3) : wB ns bs mem y (bs i + 3 * r + c) = y i r c :=
  (wB_aux ns bs mem y hD _ (List.nodup_finRange k)).2 i (List.mem_finRange i) r c
theorem wB_out (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs)
    (a : ℕ) (ha : ∀ i, a < bs i ∨ bs i + 3 * ns i ≤ a) : wB ns bs mem y a = mem a :=
  (wB_aux ns bs mem y hD _ (List.nodup_finRange k)).1 a fun i _ => ha i
theorem cat_comp {α : Type} (y : (i : Fin k) → Fin (ns i) → α) (σs : (i : Fin k) → Perm (Fin (ns i))) :
    cat ns (fun i => y i ∘ σs i) = cat ns y ∘ OptShuffle.multiBlockPerm ns σs := by
  funext j
  simp only [cat, Function.comp, OptShuffle.multiBlockPerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl
end blocks
def nrmA {n : ℕ} (x : Fin n → Rec w 3) : Fin n → Rec w 3 := fun j => nrm (x j)
theorem nrmA_comp {n : ℕ} (x : Fin n → Rec w 3) (π : Perm (Fin n)) : nrmA (x ∘ π) = nrmA x ∘ π := rfl
theorem nrm_nrm (hw : 1 ≤ w) (e : Ent w) : nrm (nrm e) = nrm e := by
  unfold nrm; rw [CircA1.decElem_encElem' hw]
theorem mkR_nrm (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = mkR r := by
  have h1 := mk_nrm hw r
  rw [dec_nrm hw] at h1
  show mkW (nrm r 0) = mkW (r 0)
  rw [h1]
  unfold mkW decElem
  by_cases h : r 0 = Word.ofNat w 1
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]
theorem nrm_dummy (hw : 1 ≤ w) (r : Rec w 3) (h : mkR (nrm r) = false) : nrm r = zR := by
  have h1 := mk_nrm hw r
  change mkW (nrm r 0) = false at h
  rw [h, dec_nrm hw] at h1
  unfold nrm
  cases hd : decElem r with
  | none => rfl
  | some kv => rw [hd] at h1; simp at h1
theorem RunD_detA {c c' : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD (c ++ c') m = PerfORAM.RunD c' (runD c m) := by
  rw [PerfORAM.RunD_append, PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m), PMF.pure_bind]
theorem RunD_detE {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD c m = PMF.pure (runD c m) :=
  PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m)
theorem RunD_plcA (c0 c' : Circuit (OblivRAM.Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (m : Mem w) :
    PerfORAM.RunD (Shuf.plc c0 (s * n) B S Q ++ c') m = (PMF.uniformOfFintype c0.Tape).bind fun u =>
      PerfORAM.RunD c' (PerfORAM.writeRecs (Shuf.zW Q B m) S (OptShuffle.output c0 u (readRecs w s n S m))) := by
  rw [PerfORAM.RunD_append, Shuf.plc_law c0 s n B S Q hs hB h m, PMF.bind_map]; rfl
theorem det_zBlk_aux {k : ℕ} (bs rz : Fin k → ℕ) : ∀ l : List (Fin k),
    Circuit.Deterministic (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧
    ∀ m : Mem w, runD (l.flatMap fun i => PerfORAM.Circ.fillC (bs i) (rz i) (OblivRAM.Word.zero w)) m =
      fun a => if ∃ i ∈ l, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  intro l
  induction l with
  | nil => exact ⟨fun g hg => by simp at hg, fun m => by funext a; rw [if_neg (by simp)]; rfl⟩
  | cons j l ih =>
    refine ⟨?_, fun m => ?_⟩
    · rw [List.flatMap_cons]; exact det_append (PerfORAM.Circ.fillC_det _ _ _) ih.1
    · rw [List.flatMap_cons, runD_append, runD_fill, ih.2]
      funext a
      by_cases h1 : bs j ≤ a ∧ a < bs j + rz j
      · rw [if_pos (show ∃ i ∈ j :: l, bs i ≤ a ∧ a < bs i + rz i from ⟨j, List.mem_cons_self .., h1⟩)]
        split_ifs <;> rfl
      · rw [if_neg h1]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
        · rintro ⟨i, hi, h⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd h h1
          · exact ⟨i, hi, h⟩
theorem det_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : (zBlk (w := w) bs rz).Deterministic :=
  (det_zBlk_aux bs rz _).1
theorem runD_zBlk {k : ℕ} (bs rz : Fin k → ℕ) (m : Mem w) :
    runD (zBlk bs rz) m = fun a => if ∃ i, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  unfold zBlk
  rw [(det_zBlk_aux bs rz (List.finRange k)).2 m]
  funext a; simp
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def gath (mem : Mem w) : Fin (Sz ns) → Rec w 3 := fun j => nrm (entAt mem (adr ns bs j) 0)
def clean (mem : Mem w) : Mem w := fun a =>
  if (Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨ (tb ≤ a ∧ a < tb + tSp) ∨
      (∃ i, bs i ≤ a ∧ a < bs i + rz i) then OblivRAM.Word.zero w else mem a
variable {ns bs rz W Q tb tSp nT}
theorem B_le (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    Bo ns ≤ Bq ns nT ∧ Bm ns ≤ Bq ns nT ∧ Bc ns ≤ Bq ns nT ∧ Br nT ≤ Bq ns nT := by
  unfold Bq; omega
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
theorem hA_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∀ b ∈ adrL ns bs, b + 3 ≤ W ∨ W + 3 * (adrL ns bs).length ≤ b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  rw [adrL_length]
  obtain ⟨i, h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
  have := h.hrz i
  rcases h.hBW i with h3 | h3
  · left; omega
  · right; show W + 3 * Sz ns ≤ _; omega
theorem readRecs_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (gC (adrL ns bs) W) mem) = gath ns bs mem := by
  funext j c
  have e := congrFun (gC_at (adrL ns bs) W mem (hA_gath h) j (by rw [adrL_length]; exact j.2)) c
  simp only [entAt] at e
  simp only [readRecs, gath]
  rw [show W + 3 * (j : ℕ) + (c : ℕ) = W + 3 * j + c from rfl, e, adrL_getD]
theorem readRecs_zgath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (zBlk bs rz) (runD (gC (adrL ns bs) W) mem)) = gath ns bs mem := by
  rw [← readRecs_gath h mem, runD_zBlk]
  funext j c
  simp only [readRecs]
  have hj := j.2; have hc := c.2
  rw [if_neg]
  rintro ⟨i, h1, h2⟩
  rcases h.hBW i with h3 | h3 <;> omega
theorem rest_law (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      (∀ y : Fin (Sz ns) → Rec w 3, ∀ i j : Fin (Sz ns), i ≤ j →
        mkR (y (σc (fun k => mkR (y k)) j)) = true → mkR (y (σc (fun k => mkR (y k)) i)) = true) ∧
      ∀ mem : Mem w, PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT) mem =
        (PMF.uniformOfFintype (mul0 hM ns).Tape).bind fun tm =>
          (PMF.uniformOfFintype (rd0 (w := w) hR nT).Tape).map fun tr =>
            PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
              (OptShuffle.output (rd0 hR nT) tr (Exch.cmpT (T := nT) mkR zR σc
                (nrmA (OptShuffle.output (mul0 hM ns) tm (gath ns bs mem))))) := by
  obtain ⟨σ, hT, hr⟩ := cmpK_run hC (Sz ns) W Q ⟨h.hS, by have := (B_le h).2.2.1; unfold Bc at this; rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega⟩
  refine ⟨σ, fun y i j hij hj => (hT y).2 i j hij hj, fun mem => ?_⟩
  have hBl := B_le h
  have hcM : (mul0 (w := w) hM ns).cost ≤ Bm ns := by
    obtain ⟨c, hc, -, -, h1, -⟩ := mul0_spec (w := w) hM ns h.hS; rw [hc]; exact h1
  have hcR : (rd0 (w := w) hR nT).cost ≤ Br nT := by
    obtain ⟨c, hc, -, -, h1, -⟩ := rd0_spec (w := w) hR nT h.hnT; rw [hc]; exact h1
  have hWQm : W + 3 * Sz ns ≤ Q ∨ Q + Bm ns ≤ W := by rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega
  have hTQr : tb + 3 * nT ≤ Q ∨ Q + Br nT ≤ tb := by
    have := h.hTs; rcases h.hQT with h1 | h1 <;> [right; left] <;> omega
  unfold rest
  rw [RunD_detA (det_gC _ _), RunD_detA (det_zBlk bs rz),
    RunD_plcA (mul0 hM ns) _ 3 (Sz ns) (Bm ns) W Q (by norm_num) hcM hWQm]
  refine congrArg (PMF.bind _) (funext fun tm => ?_)
  rw [RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (cmpK_props hC _ _ _).1,
    RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (det_gC _ _),
    RunD_plcA (rd0 hR nT) _ 3 nT (Br nT) tb Q (by norm_num) hcR hTQr]
  refine congrArg (PMF.bind _) (funext fun tr => ?_)
  rw [RunD_detE (det_append (PerfORAM.Circ.fillC_det _ _ _) (PerfORAM.Circ.fillC_det _ _ _))]
  refine congrArg PMF.pure ?_
  have hBl' := hBl
  obtain ⟨hBo, hBm, hBc, hBr⟩ := hBl'
  have hTs := h.hTs
  rw [readRecs_zgath h mem]
  set m1 := runD (gC (adrL ns bs) W) mem with hm1
  obtain ⟨hf1, -⟩ := gC_spec (adrL ns bs) W mem (hA_gath h)
  rw [adrL_length] at hf1
  set m1z := runD (zBlk bs rz) m1 with hm1z
  set y := OptShuffle.output (mul0 hM ns) tm (gath ns bs mem) with hy0
  set m2 := PerfORAM.writeRecs (Shuf.zW Q (Bm ns) m1z) W y with hm2
  rw [runD_fill Q (Bc ns)]
  set m3a : Mem w := fun a => if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a with hm3a
  have hy : readRecs w 3 (Sz ns) W m3a = y := by
    funext j c
    have hj := j.2; have hc := c.2
    have hlt : 3 * (j : ℕ) + c < 3 * Sz ns := by omega
    simp only [readRecs, m3a]
    rw [if_neg (by rcases h.hWQ with h1 | h1 <;> omega)]
    exact PerfORAM.writeRecs_apply_in _ _ _ j c
  rw [hr m3a (fun a h1 h2 => by simp only [m3a]; rw [if_pos ⟨h1, h2⟩]), hy]
  set σy := σ (fun i => mkW (OptCompact.header (by norm_num) (y i))) with hσy
  set m3 := PerfORAM.writeRecs m3a W (y ∘ σy) with hm3
  rw [runD_fill tb tSp]
  set m4a : Mem w := fun a => if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a with hm4a
  set kk := min nT (Sz ns) with hkk
  have hAk : ∀ b ∈ cpA W kk, b + 3 ≤ tb ∨ tb + 3 * (cpA W kk).length ≤ b := by
    intro b hb
    simp only [cpA, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [cpA_length]
    have : kk ≤ Sz ns := min_le_right _ _
    have : kk ≤ nT := min_le_left _ _
    rcases h.hWT with h1 | h1 <;> omega
  obtain ⟨hf5, -⟩ := gC_spec (cpA W kk) tb m4a hAk
  rw [cpA_length] at hf5
  set m4 := runD (gC (cpA W kk) tb) m4a with hm4
  have hmk : (fun k => mkR (nrmA y k)) = fun i => mkW (OptCompact.header (by norm_num) (y i)) := by
    funext i; exact mkR_nrm h.hw (y i)
  have hu : readRecs w 3 nT tb m4 = Exch.cmpT mkR zR σ (nrmA y) := by
    funext j c
    have hj := j.2; have hc := c.2
    simp only [readRecs, Exch.cmpT]
    rw [hmk]
    by_cases hjS : (j : ℕ) < Sz ns
    · rw [dif_pos hjS]
      have hjk : (j : ℕ) < kk := lt_min hj hjS
      have e := congrFun (gC_at (cpA W kk) tb m4a hAk j (by rw [cpA_length]; exact hjk)) c
      simp only [entAt] at e
      rw [← hm4] at e
      rw [e, cpA_getD W kk _ hjk]
      simp only [nrmA, ← hσy]
      congr 1
      funext c'
      simp only [entAt, m4a]
      have hc' := c'.2
      rw [if_neg (by rcases h.hWT with h1 | h1 <;> omega)]
      simp only [m3]
      rw [show W + 3 * (j : ℕ) + 3 * 0 + (c' : ℕ) = W + 3 * j + c' by ring]
      exact PerfORAM.writeRecs_apply_in _ _ _ ⟨j, hjS⟩ c'
    · rw [dif_neg hjS]
      rw [hf5 _ (Or.inr (by have : kk ≤ Sz ns := min_le_right _ _; omega))]
      simp only [m4a]
      rw [if_pos (by omega)]
      rfl
  rw [hu, runD_append, runD_fill Q (Bq ns nT), runD_fill W (3 * Sz ns)]
  set v := OptShuffle.output (rd0 hR nT) tr (Exch.cmpT mkR zR σ (nrmA y)) with hv
  funext a
  beta_reduce
  by_cases hA : tb ≤ a ∧ a < tb + 3 * nT
  · obtain ⟨i, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := nT) tb a hA
    have hi := i.2; have hc := c.2
    have n2 : ¬ (W ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < W + 3 * Sz ns) := by
      rcases h.hWT with h1 | h1 <;> omega
    have n3 : ¬ (Q ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < Q + Bq ns nT) := by
      rcases h.hQT with h1 | h1 <;> omega
    rw [if_neg n2, if_neg n3, PerfORAM.writeRecs_apply_in, PerfORAM.writeRecs_apply_in]
  · have hout : a < tb ∨ tb + 3 * nT ≤ a := by omega
    rw [PerfORAM.writeRecs_apply_out (clean ns bs rz W Q tb tSp nT mem) tb _ a hout,
      PerfORAM.writeRecs_apply_out (Shuf.zW Q (Br nT) m4) tb _ a hout]
    unfold clean
    beta_reduce
    by_cases hW : W ≤ a ∧ a < W + 3 * Sz ns
    · rw [if_pos hW, if_pos (Or.inr (Or.inl hW))]
    rw [if_neg hW]
    by_cases hQ : Q ≤ a ∧ a < Q + Bq ns nT
    · rw [if_pos hQ, if_pos (Or.inl hQ)]
    rw [if_neg hQ]
    have nQr : ¬ (Q ≤ a ∧ a < Q + Br nT) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Br nT then OblivRAM.Word.zero w else m4 a) = _
    rw [if_neg nQr, hf5 a (by have : kk ≤ nT := min_le_left _ _; omega)]
    show (if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a) = _
    by_cases hT' : tb ≤ a ∧ a < tb + tSp
    · rw [if_pos hT', if_pos (Or.inr (Or.inr (Or.inl hT')))]
    rw [if_neg hT']
    have hWo : a < W ∨ W + 3 * Sz ns ≤ a := by omega
    rw [hm3, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQc : ¬ (Q ≤ a ∧ a < Q + Bc ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a) = _
    rw [if_neg nQc, hm2, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQm : ¬ (Q ≤ a ∧ a < Q + Bm ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bm ns then OblivRAM.Word.zero w else m1z a) = _
    rw [if_neg nQm, hm1z, runD_zBlk]
    beta_reduce
    by_cases hB : ∃ i, bs i ≤ a ∧ a < bs i + rz i
    · rw [if_pos hB, if_pos (Or.inr (Or.inr (Or.inr hB)))]
    rw [if_neg hB, if_neg (show ¬ ((Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨
      (tb ≤ a ∧ a < tb + tSp) ∨ ∃ i, bs i ≤ a ∧ a < bs i + rz i) from fun h' => by
        rcases h' with h' | h' | h' | h'
        · exact hQ h'
        · exact hW h'
        · exact hT' h'
        · exact hB h')]
    exact hf1 a hWo
theorem upd_avg {k : ℕ} {ns : Fin (k + 1) → ℕ} {β : Type} (H : ((i : Fin (k + 1)) → Perm (Fin (ns i))) → PMF β) :
    ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π₀ => H (Function.update σs 0 π₀)) =
    (PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind H := by
  let e : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) ≃
      ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) :=
    { toFun := fun p => (Function.update p.1 0 p.2, p.1 0)
      invFun := fun p => (Function.update p.1 0 p.2, p.1 0)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Shuf.bind_prod (fun p : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) =>
    H (Function.update p.1 0 p.2))]
  rw [show (fun p : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) =>
    H (Function.update p.1 0 p.2)) = H ∘ (Prod.fst ∘ e) from rfl, ← PMF.bind_map,
    PerfORAM.map_uniform_equiv, PerfORAM.uniform_map_fst]
theorem mulL_avg {n : ℕ} {β : Type} (σ₀ : Perm (Fin n)) (H : Perm (Fin n) → PMF β) :
    ((PMF.uniformOfFintype (Perm (Fin n))).bind fun π => H (σ₀ * π)) =
      (PMF.uniformOfFintype (Perm (Fin n))).bind H := by
  rw [show (fun π => H (σ₀ * π)) = H ∘ (Equiv.mulLeft σ₀) from rfl, ← PMF.bind_map,
    show ⇑(Equiv.mulLeft σ₀) = id ∘ ⇑(Equiv.mulLeft σ₀) from rfl, PerfORAM.map_uniform_equiv, PMF.map_id]
section law
variable {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem wB_upd (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) (v : Fin (ns 0) → Rec w 3) :
    PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) (bs 0) v =
      Shuf.zW Q (Bo ns) (wB ns bs mem (Function.update y 0 v)) := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  funext a
  by_cases h0 : bs 0 ≤ a ∧ a < bs 0 + 3 * ns 0
  · obtain ⟨r, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := ns 0) (bs 0) a h0
    have hr := r.2; have hc := c.2; have := h.hrz 0
    rw [PerfORAM.writeRecs_apply_in]
    simp only [Shuf.zW]
    rw [if_neg (by rcases h.hBQ 0 with h1 | h1 <;> omega), wB_in ns bs mem _ hD 0 r c]
    simp
  · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (by omega)]
    simp only [Shuf.zW]
    split_ifs with hq
    · rfl
    · by_cases hb : ∃ i, bs i ≤ a ∧ a < bs i + 3 * ns i
      · obtain ⟨i, hi1, hi2⟩ := hb
        have hi0 : i ≠ 0 := by rintro rfl; exact h0 ⟨hi1, hi2⟩
        obtain ⟨r, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := ns i) (bs i) a ⟨hi1, hi2⟩
        rw [wB_in ns bs mem _ hD i r c, wB_in ns bs mem _ hD i r c, Function.update_of_ne hi0]
      · push_neg at hb
        have hb' : ∀ i, a < bs i ∨ bs i + 3 * ns i ≤ a := fun i => by
          by_cases h1 : bs i ≤ a
          · exact Or.inr (hb i h1)
          · exact Or.inl (by omega)
        rw [wB_out ns bs mem _ hD a hb', wB_out ns bs mem _ hD a hb']
theorem gath_wB (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) :
    gath ns bs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) = cat ns (fun i r => nrm (y i r)) := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  have e1 : ∀ (i : Fin (k + 1)) (r : Fin (ns i)) (c : Fin 3),
      Shuf.zW Q (Bo ns) (wB ns bs mem y) (bs i + 3 * r + 3 * 0 + c) = y i r c := by
    intro i r c
    have hr := r.2; have hc := c.2; have := h.hrz i
    unfold Shuf.zW
    rw [if_neg (by rcases h.hBQ i with h1 | h1 <;> omega)]
    rw [show bs i + 3 * (r : ℕ) + 3 * 0 + (c : ℕ) = bs i + 3 * r + c by ring]
    exact wB_in ns bs mem y hD i r c
  funext j
  simp only [gath, cat]
  congr 1
  funext c
  exact e1 _ _ c
theorem clean_wB (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) :
    clean ns bs rz W Q tb tSp nT (Shuf.zW Q (Bo ns) (wB ns bs mem y)) = clean ns bs rz W Q tb tSp nT mem := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  funext a
  unfold clean
  split_ifs with hc
  · rfl
  · push_neg at hc
    simp only [Shuf.zW]
    rw [if_neg (fun h' => by have := hc.1; omega)]
    apply wB_out ns bs mem y hD a
    intro i
    have hci := hc.2.2.2 i; have hri := h.hrz i
    by_cases h1 : bs i ≤ a
    · exact Or.inr (by have := hci h1; omega)
    · exact Or.inl (by omega)
theorem upd_comp (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) (σs : (i : Fin (k + 1)) → Perm (Fin (ns i)))
    (π : Perm (Fin (ns 0))) :
    Function.update (fun i => y i ∘ σs i) 0 ((y 0 ∘ σs 0) ∘ π) =
      fun i => y i ∘ Function.update σs 0 (σs 0 * π) i := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [Function.comp_assoc]
  · simp [Function.update_of_ne hi]
end law
end circ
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
end counter
theorem bt_tgt (K : ℕ) {r : ℕ} (hr : 1 ≤ r) : bt K r (tgt K r) = r :=
  Nat.findGreatest_eq ⟨hr, rfl⟩
theorem bt_succ (K r i : ℕ) (h : tgt K (r + 1) ≠ i) : bt K (r + 1) i = bt K r i := by
  unfold bt
  rw [Nat.findGreatest_succ, if_neg (fun h' => h h'.2)]
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Lazy
open OblivRAM OblivHT OblivHT2 OblivRAMLib
open scoped ENNReal
variable {w K n : ℕ}
variable {S U : Type}
theorem guardQ_eq_some {x : Option (Word w)} {L : List (Option (Word w))} {k : Word w}
    (h : guardQ x L = some k) : x = some k ∧ some k ∉ L := by
  unfold guardQ at h
  rcases x with _ | k'
  · cases h
  · simp only at h
    split_ifs at h with hm
    cases h; exact ⟨rfl, hm⟩
def Env.guarded (E : Env w S U) : Env w (S × List (Option (Word w))) U where
  ν := E.ν
  g j z u := (E.g j z.1 u, z.2)
  q z := guardQ (E.q z.1) z.2
  rc z x := (E.rc z.1 x, z.2 ++ [E.q z.1])
  d := E.d
def rawQ (E : Env w S U) (j : ℕ) (s : S) (ρ : ℕ → U) (h : LHist w) : List (Option (Word w)) :=
  (List.range h.length).map fun i => envNext E j s ρ (h.take i)
theorem rawQ_cons (E : Env w S U) (j : ℕ) (s : S) (ρ : ℕ → U) (x : Option (Word w) × Trace)
    (h : LHist w) :
    rawQ E j s ρ (x :: h) =
      E.q (E.g j s (ρ 0)) :: rawQ E (j + 1) (E.rc (E.g j s (ρ 0)) x) (fun i => ρ (i + 1)) h := by
  simp only [rawQ, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl
theorem envNext_guarded (E : Env w S U) :
    ∀ (h : LHist w) (j : ℕ) (s : S) (L : List (Option (Word w))) (ρ : ℕ → U),
      envNext E.guarded j (s, L) ρ h = guardQ (envNext E j s ρ h) (L ++ rawQ E j s ρ h) := by
  intro h
  induction h with
  | nil => intro j s L ρ; simp [envNext, Env.guarded, rawQ]
  | cons x h ih =>
    intro j s L ρ
    simp only [envNext]
    rw [show E.guarded.rc (E.guarded.g j (s, L) (ρ 0)) x =
      (E.rc (E.g j s (ρ 0)) x, L ++ [E.q (E.g j s (ρ 0))]) from rfl, ih, rawQ_cons,
      List.append_assoc, List.singleton_append]
theorem valid_guarded (E : Env w S U) (I : Fin n → Elem w) (hD : DistinctKeys I) (j : ℕ) (s : S)
    {T : ℕ} (ρ : Fin T → U) : Valid (envAdv E.guarded I j (s, []) ρ) := by
  refine ⟨hD, fun h k hk hmem => ?_⟩
  have hk' : guardQ (envNext E j s (ext E.d ρ) h) ([] ++ rawQ E j s (ext E.d ρ) h) = some k := by
    rw [← envNext_guarded]; exact hk
  obtain ⟨_, hnot⟩ := guardQ_eq_some hk'
  apply hnot
  simp only [queried, List.mem_map, List.mem_range] at hmem
  obtain ⟨i, hi, hik⟩ := hmem
  have hik' : guardQ (envNext E j s (ext E.d ρ) (h.take i))
      ([] ++ rawQ E j s (ext E.d ρ) (h.take i)) = some k := by
    rw [← envNext_guarded]; exact hik
  obtain ⟨hraw, _⟩ := guardQ_eq_some hik'
  rw [List.nil_append]
  simp only [rawQ, List.mem_map, List.mem_range]
  exact ⟨i, hi, hraw⟩
end Headline.Lazy
end
section
set_option autoImplicit false
namespace Headline.HAmort
open Headline.HSched Headline.Inst Headline.RInst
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
end Headline.HAmort
end
section
set_option autoImplicit false
namespace Headline.HCost
open OblivRAM Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
section space
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h
theorem two_L : 2 ^ LL N ≤ 2 * N := by
  have h1 := N_gt h; have h2 := L_ge h
  have : 2 ^ LL N = 2 * 2 ^ (LL N - 1) := by rw [← pow_succ']; congr 1; omega
  omega
include ht
end space
end Headline.HCost
end
section
set_option autoImplicit false
namespace Headline.WSys
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy
variable {w K n : ℕ}
noncomputable def oB {Ω β : Type} (f : Ω → PMF (Option β)) : Option Ω → PMF (Option β)
  | none => PMF.pure none
  | some s => f s
noncomputable def runS {Ω : Type} : List (Step Ω) → Ω → PMF (Option Ω)
  | [], s => PMF.pure (some s)
  | f :: l, s => (f s).bind (oB (runS l))
theorem runS_nil {Ω : Type} (s : Ω) : runS [] s = PMF.pure (some s) := rfl
theorem runS_cons {Ω : Type} (f : Step Ω) (l : List (Step Ω)) (s : Ω) :
    runS (f :: l) s = (f s).bind (oB (runS l)) := rfl
theorem oB_bind {Ω β γ : Type} (f : Ω → PMF (Option β)) (g : β → PMF (Option γ)) (o : Option Ω) :
    (oB f o).bind (oB g) = oB (fun s => (f s).bind (oB g)) o := by
  rcases o with _ | s
  · simp only [oB, PMF.pure_bind]
  · rfl
theorem runS_append {Ω : Type} (l₁ l₂ : List (Step Ω)) (s : Ω) :
    runS (l₁ ++ l₂) s = (runS l₁ s).bind (oB (runS l₂)) := by
  induction l₁ generalizing s with
  | nil => simp only [List.nil_append, runS_nil, PMF.pure_bind, oB]
  | cons f l ih =>
    simp only [List.cons_append, runS_cons, PMF.bind_bind]
    congr 1; funext o
    rw [oB_bind]
    rcases o with _ | s'
    · rfl
    · exact ih s'
noncomputable def envOf {S : Type} (U : ℕ → Type) (ν : ∀ j, PMF (U j)) (g : ∀ j, S → U j → S)
    (q : S → Option (Word w)) (rc : S → Option (Word w) × Trace → S) : Env w S (Σ j, U j) where
  ν j := (ν j).map fun u => ⟨j, u⟩
  g j s z := if h : z.1 = j then g j s (h ▸ z.2) else s
  q := q
  rc := rc
  d := ⟨0, (ν 0).support_nonempty.choose⟩
def lifeL {Ω : Type} (segs : ℕ → List (Step Ω)) (lX : Step Ω) : ℕ → ℕ → List (Step Ω)
  | _, 0 => []
  | j, T + 1 => segs j ++ lX :: lifeL segs lX (j + 1) T
section real
variable {Ω S U : Type} {m₁ m₂ : ℕ} (E : Env w S U) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
  (mk : S → XSt w K m₁ m₂ → Ω) (fin : S → OutcomeX w n m₁ m₂ → Ω)
  (segs : ℕ → List (Step Ω)) (lX xX : Step Ω)
  (hseg : ∀ j s x, runS (segs j) (mk s x) = (E.ν j).map fun u => some (mk (E.g j s u) x))
  (hlX : ∀ s x, lX (mk s x) =
    (M.run O fuel (setIn x.r (lookupCmdX x.S₁ x.S₂ (E.q s))) x.mem).map fun
      | none => none
      | some (r', mem', tr) => some (mk (E.rc s (combAnswer x.S₁ x.S₂ (E.q s) (answer r'), tr))
          ⟨x.tb, x.S₁, x.S₂, r', mem', x.h ++ [(combAnswer x.S₁ x.S₂ (E.q s) (answer r'), tr)]⟩))
  (hxX : ∀ s x, xX (mk s x) =
    (M.run O fuel (setIn x.r extractCmd) x.mem).map fun
      | none => none
      | some (_, mem3, te) => some (fin s (x.tb, x.S₁, x.S₂, x.h, readArr n mem3, te)))
noncomputable def extK (tb : Trace) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    Option (S × Regs w K × Mem w × LHist w) → PMF (Option Ω)
  | none => PMF.pure none
  | some (s, r2, mem2, h) =>
    (M.run O fuel (setIn r2 extractCmd) mem2).map fun
      | none => none
      | some (_, mem3, te) => some (fin s (tb, S₁, S₂, h, readArr n mem3, te))
include hseg hlX hxX in
theorem real_life : ∀ (T j : ℕ) (s : S) (x : XSt w K m₁ m₂),
    runS (lifeL segs lX j T ++ [xX]) (mk s x) =
      (lazyLookupsX E M fuel O x.S₁ x.S₂ j T s x.r x.mem x.h).bind
        (extK M fuel O fin x.tb x.S₁ x.S₂) := by
  intro T
  induction T with
  | zero =>
    intro j s x
    simp only [lifeL, List.nil_append, runS_cons, hxX, lazyLookupsX, PMF.pure_bind, extK,
      PMF.bind_map]
    congr 1; funext o
    rcases o with _ | ⟨_, mem3, te⟩ <;> rfl
  | succ T ih =>
    intro j s x
    simp only [lifeL, List.append_assoc, List.cons_append, runS_append, hseg, PMF.bind_map,
      lazyLookupsX, PMF.bind_bind]
    congr 1; funext u
    simp only [Function.comp, oB, runS_cons, hlX, PMF.bind_map]
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · show PMF.pure none = (PMF.pure none).bind _
      rw [PMF.pure_bind]; rfl
    · simp only [Function.comp, oB]
      exact ih (j + 1) _ _
variable (s0 : Trace → S) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (bX : Step Ω) (p : Ω)
  (hbX : bX p = (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).map fun
      | none => none
      | some (r1, mem1, tb) => some (mk (s0 tb) ⟨tb, readArrAt (3 * n) m₁ mem1,
          readArrAt (3 * n + 3 * m₁) m₂ mem1, r1, mem1, []⟩))
include hseg hlX hxX hbX in
theorem real_split (T : ℕ) :
    runS (bX :: (lifeL segs lX 0 T ++ [xX])) p =
      (lazyWithX m₁ m₂ E s0 M fuel O I T π).map (Option.map fun z => fin z.2 z.1) := by
  rw [runS_cons, hbX, PMF.bind_map, lazyWithX, PMF.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨r1, mem1, tb⟩
  · simp only [Function.comp, oB, PMF.pure_map]; rfl
  · simp only [Function.comp, oB]
    rw [real_life E M fuel O mk fin segs lX xX hseg hlX hxX T 0, PMF.map_bind]
    congr 1; funext o'
    rcases o' with _ | ⟨s, r2, mem2, h⟩
    · simp only [extK, PMF.pure_map]; rfl
    · simp only [extK, PMF.map_comp]
      congr 1; funext o''
      rcases o'' with _ | ⟨_, mem3, te⟩ <;> rfl
end real
section ideal
variable {Ω S U : Type} {m₁ m₂ : ℕ} (E : Env w S U) (Sim : ℕ → PMF (List Trace))
  (κ : StashKernel w n m₁ m₂)
  (mk : S → ISt w n → Ω) (fin : S → OutcomeX w n m₁ m₂ → Ω)
  (segs : ℕ → List (Step Ω)) (lX xX : Step Ω)
  (hseg : ∀ j s y, runS (segs j) (mk s y) = (E.ν j).map fun u => some (mk (E.g j s u) y))
  (hlX : ∀ s y, lX (mk s y) =
    PMF.pure (some (mk (E.rc s (idealAnswer y.I (E.q s), y.L.getD (y.h.length + 1) []))
      ⟨y.I, y.L, y.h ++ [(idealAnswer y.I (E.q s), y.L.getD (y.h.length + 1) [])], y.Q ++ [E.q s]⟩)))
  (T : ℕ)
  (hxX : ∀ s y, xX (mk s y) =
    (κ y.I y.Q (y.L.getD 0 []) y.h).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
        some (fin s (y.L.getD 0 [], placeArr y.I f.1 ∘ ⇑σ₁, placeArr y.I f.2 ∘ ⇑σ₂, y.h,
          tableOf y.I f y.Q ∘ ⇑σ, y.L.getD (T + 1) [])))
include hseg hlX in
theorem ideal_life : ∀ (T' j : ℕ) (s : S) (y : ISt w n),
    runS (lifeL segs lX j T') (mk s y) =
      (lazyIdeal E y.I (fun i => y.L.getD i []) j T' s y.h y.Q).map fun z =>
        some (mk z.1 ⟨y.I, y.L, z.2.1, z.2.2⟩) := by
  intro T'
  induction T' with
  | zero =>
    intro j s y
    simp only [lifeL, runS_nil, lazyIdeal, PMF.pure_map]
  | succ T' ih =>
    intro j s y
    simp only [lifeL, runS_append, hseg, PMF.bind_map, lazyIdeal, PMF.map_bind]
    congr 1; funext u
    simp only [Function.comp, oB, runS_cons, hlX, PMF.pure_bind]
    exact ih (j + 1) _ _
variable (s0 : Trace → S) (I : Fin n → Elem w) (bX : Step Ω) (p : Ω)
  (hbX : bX p = (Sim T).map fun L => some (mk (s0 (L.getD 0 [])) ⟨I, L, [], []⟩))
include hseg hlX hxX hbX in
theorem ideal_split :
    runS (bX :: (lifeL segs lX 0 T ++ [xX])) p =
      (lazyIdealX m₁ m₂ Sim κ E s0 I T).map (Option.map fun z => fin z.2 z.1) := by
  rw [runS_cons, hbX, PMF.bind_map, lazyIdealX, PMF.map_bind]
  congr 1; funext L
  simp only [Function.comp, oB, runS_append]
  rw [ideal_life E mk segs lX hseg hlX T 0, PMF.bind_map, PMF.map_bind]
  congr 1; funext z
  simp only [Function.comp, oB, runS_cons, hxX, PMF.map_bind, PMF.bind_bind]
  congr 1; funext f
  congr 1; funext σ₁
  congr 1; funext σ₂
  rw [PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl
end ideal
theorem split {Ω : Type} (pre life post : List (Step Ω)) (s : Ω) :
    runS (pre ++ life ++ post) s =
      (runS pre s).bind (oB fun p => (runS life p).bind (oB (runS post))) := by
  rw [runS_append, runS_append, PMF.bind_bind]
  congr 1; funext o
  rw [oB_bind]
theorem oB_map {Ω S β : Type} {m₁ m₂ : ℕ} (g : OutcomeX w n m₁ m₂ × S → Ω) (k : Ω → PMF (Option β))
    (μ : PMF (Option (OutcomeX w n m₁ m₂ × S))) :
    (μ.map (Option.map g)).bind (oB k) = μ.bind (oB fun z => k (g z)) := by
  rw [PMF.bind_map]
  congr 1; funext o
  rcases o with _ | z <;> rfl
end Headline.WSys
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
@[simp] theorem rsA_extA {n : ℕ} (I : Fin n → Elem w) : rsA n (extA I) = I := by
  funext j; simp [rsA, extA, j.2]
def Ev.off {Lab : Type} (X : ℕ) : Ev Lab → Prop
  | .bld i => i ≠ X
  | .lk i => i ≠ X
  | .ext i => i ≠ X
  | _ => True
def Ev.tok {Lab : Type} (k : ℕ) : Ev Lab → Prop
  | .ext i => k < i
  | _ => True
def Ev.isX {Lab : Type} (X : ℕ) : Ev Lab → Bool
  | .bld i => decide (i = X)
  | .lk i => decide (i = X)
  | .ext i => decide (i = X)
  | _ => false
theorem gIn_distinct {n : ℕ} (a : Fin n → Elem w) : DistinctKeys (gIn a) := by
  unfold gIn
  split_ifs with h
  · exact h
  · intro i j k v v' hi; simp at hi
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem runF_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    runF P k O (l₁ ++ l₂) ω = (runF P k O l₁ ω).bind (runF P k O l₂) := by
  induction l₁ generalizing ω with
  | nil => simp only [List.nil_append, runF, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runF, PMF.bind_bind]
    congr 1; funext ω'; exact ih ω'
noncomputable def liftF (e : Ev P.Lab) : Step P.St := fun ω => (stepF P k O e ω).map some
theorem runS_lift (l : List (Ev P.Lab)) (ω : P.St) :
    runS (l.map (liftF P k O)) ω = (runF P k O l ω).map some := by
  induction l generalizing ω with
  | nil => simp only [List.map_nil, runS_nil, runF, PMF.pure_map]
  | cons e l ih =>
    simp only [List.map_cons, runS_cons, liftF, runF, PMF.bind_map, PMF.map_bind]
    congr 1; funext ω'; exact ih ω'
end steps
section dead
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem supp_some {α β : Type} {μ : PMF α} {f : α → Option β} {b : β}
    (h : some b ∈ (μ.map f).support) : ∃ a, f a = some b := by
  rw [PMF.support_map] at h; obtain ⟨a, -, ha⟩ := h; exact ⟨a, ha⟩
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem stepN_dead (e : Ev P.Lab) (ω : P.St) :
    ∀ ω', some ω' ∈ (stepN P k O e ω).support → ω'.dead = ω.dead := by
  intro ω' h
  cases e with
  | env l => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | mrg i => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | bld i =>
    simp only [stepN, bldS] at h
    split_ifs at h
    · obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
    · obtain ⟨o, ho⟩ := supp_some h
      rcases o with _ | ⟨r1, mem1, tb⟩
      · cases ho
      · cases ho; rfl
  | lk i =>
    simp only [stepN, lkS] at h
    split_ifs at h
    · split at h <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl)
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨r', mem', tr⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
  | ext i =>
    simp only [stepN, extS] at h
    split_ifs at h
    · split at h
      · simp only [extI, PMF.mem_support_bind_iff] at h
        obtain ⟨f, -, σ₁, -, σ₂, -, h⟩ := h
        obtain ⟨σ, hσ⟩ := supp_some h; cases hσ; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨_, mem3, te⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
theorem stepF_dead (e : Ev P.Lab) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.dead = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · rfl
  · show ω''.dead = true
    rw [stepN_dead P k O e ω ω'' ho, hd]
theorem runF_dead (l : List (Ev P.Lab)) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.dead = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hd
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω'', h1, h2⟩ := h
    exact ih ω'' (stepF_dead P k O e ω hd ω'' h1) ω' h2
def DeadK {β : Type} (Kf : P.St → PMF (Option β)) : Prop := ∀ ω : P.St, ω.dead = true → Kf ω = PMF.pure none
theorem runF_deadK {β : Type} (Kf : P.St → PMF (Option β)) (hK : DeadK P Kf) (l : List (Ev P.Lab)) :
    DeadK P fun ω => (runF P k O l ω).bind Kf := by
  intro ω hd
  show (runF P k O l ω).bind Kf = _
  rw [bind_congr_supp _ Kf (fun _ => PMF.pure none) fun a ha => hK a (runF_dead P k O l ω hd a ha),
    PMF.bind_const]
theorem outW_deadK {β : Type} (F : P.R → β) : DeadK P (outW P F) := by
  intro ω hd; simp [outW, hd]
noncomputable def toS (X : ℕ) (e : Ev P.Lab) : Step P.St :=
  if e.isX X then stepN P k O e else liftF P k O e
theorem runF_toS (X : ℕ) {β : Type} (l : List (Ev P.Lab)) (Kf : P.St → PMF (Option β))
    (hK : DeadK P Kf) (ω : P.St) :
    (runF P k O l ω).bind Kf = (runS (l.map (toS P k O X)) ω).bind (oB Kf) := by
  induction l generalizing ω with
  | nil => simp only [runF, PMF.pure_bind, List.map_nil, runS_nil, oB]
  | cons e l ih =>
    simp only [runF, List.map_cons, runS_cons, PMF.bind_bind]
    have e1 : (fun o => (oB (runS (l.map (toS P k O X))) o).bind (oB Kf)) =
        oB fun ω' => (runF P k O l ω').bind Kf := by
      funext o; rcases o with _ | ω'
      · simp only [oB, PMF.pure_bind]
      · simp only [oB]; exact (ih ω').symm
    rw [e1]
    unfold toS
    split_ifs
    · rw [stepF, PMF.bind_map]
      congr 1; funext o
      rcases o with _ | ω'
      · simp only [Function.comp, Option.getD_none, oB]
        exact runF_deadK P k O Kf hK l _ rfl
      · rfl
    · rw [liftF, PMF.bind_map]; rfl
end dead
section frame
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem mkX_sl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl i = ω.sl i := Function.update_of_ne h _ _
theorem mkX_gl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl i = ω.gl i := Function.update_of_ne h _ _
theorem gq_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    gq P i (mkX P X ω L s) = gq P i ω := by
  simp only [gq, mkX_gl P h]; rfl
theorem bldI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (Lt : List Trace) : bldI P i (mkX P X ω L s) Lt = mkX P X (bldI P i ω Lt) L s := by
  simp only [bldI, mkX, Function.update_comm (Ne.symm h)]
theorem bldR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (r1 : Regs w K) (mem1 : Mem w) (tb : Trace) :
    bldR P i (mkX P X ω L s) r1 mem1 tb = mkX P X (bldR P i ω r1 mem1 tb) L s := by
  simp only [bldR, mkX, Function.update_comm (Ne.symm h)]
theorem lkR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (x : XSt w K m₁ m₂) (r' : Regs w K) (mem' : Mem w) (tr : Trace) :
    lkR P i (mkX P X ω L s) x r' mem' tr = mkX P X (lkR P i ω x r' mem' tr) L s := by
  rw [lkR, gq_mkX P h, mkX_gl P h]
  simp only [lkR, mkX, Function.update_comm (Ne.symm h)]
theorem lkI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (I : ℕ → Elem w) (Lt : List Trace) (hh : LHist w) (Q : List (Option (Word w))) :
    lkI P i (mkX P X ω L s) I Lt hh Q = mkX P X (lkI P i ω I Lt hh Q) L s := by
  rw [lkI, gq_mkX P h, mkX_gl P h]
  simp only [lkI, mkX, Function.update_comm (Ne.symm h)]
theorem finW_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (z : OutcomeX w (P.n i) m₁ m₂) : finW P i (mkX P X ω L s) z = mkX P X (finW P i ω z) L s := by
  rw [finW, mkX_gl P h]
  simp only [finW, mkX, Function.update_comm (Ne.symm h)]
theorem stepN_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepN P k O e (mkX P X ω L s) = (stepN P k O e ω).map (Option.map fun ω' => mkX P X ω' L s) := by
  cases e with
  | env l => simp only [stepN, PMF.map_comp]; rfl
  | mrg i => simp only [stepN, PMF.map_comp]; rfl
  | bld i =>
    have h : i ≠ X := he
    simp only [stepN, bldS]
    split_ifs
    · rw [PMF.map_comp]; congr 1; funext Lt
      simp only [Function.comp, Option.map_some, bldI_mkX P h]
    · rw [PMF.map_comp]
      show _ = PMF.map _ (Machine.run (P.M i) O (P.fu i) _ (loadArr (rsA (P.n i) ((mkX P X ω L s).inp i))))
      congr 1; funext o
      rcases o with _ | ⟨r1, mem1, tb⟩
      · rfl
      · simp only [Function.comp, Option.map_some, bldR_mkX P h]
  | lk i =>
    have h : i ≠ X := he
    simp only [stepN, lkS, mkX_sl P h, gq_mkX P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩ <;>
        simp only [PMF.pure_map, Option.map_some, lkI_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨r', mem', tr⟩
        · rfl
        · simp only [Function.comp, Option.map_some, lkR_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
  | ext i =>
    have h : i ≠ X := he
    simp only [stepN, extS, mkX_sl P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [extI, PMF.map_bind, PMF.map_comp]
        congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂; congr 1; funext σ
        simp only [Function.comp, Option.map_some, finW_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨_, mem3, te⟩
        · rfl
        · simp only [Function.comp, Option.map_some, finW_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
theorem stepF_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepF P k O e (mkX P X ω L s) = (stepF P k O e ω).map fun ω' => mkX P X ω' L s := by
  rw [stepF, stepN_frame P k O X e he, stepF, PMF.map_comp, PMF.map_comp]
  congr 1; funext o
  rcases o with _ | ω' <;> rfl
theorem runF_frame (X : ℕ) (l : List (Ev P.Lab)) (hl : ∀ e ∈ l, e.off X) (ω : P.St)
    (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    runF P k O l (mkX P X ω L s) = (runF P k O l ω).map fun ω' => mkX P X ω' L s := by
  induction l generalizing ω with
  | nil => simp only [runF, PMF.pure_map]
  | cons e l ih =>
    simp only [runF]
    rw [stepF_frame P k O X e (hl e (List.mem_cons_self ..)), PMF.bind_map, PMF.map_bind]
    congr 1; funext ω'
    exact ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) ω'
end frame
section tape
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const _ _
theorem stepF_tape (e : Ev P.Lab) (he : e.tok k) (ω : P.St) :
    stepF P k O e ω = (evν P e).map (evg P k O e ω) := by
  cases e with
  | env l => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | mrg i => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | bld i =>
    simp only [stepF, stepN, bldS, evν, evg]
    split_ifs with hk
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, map_const']
      rw [← PMF.bind_pure_comp]; rfl
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      rw [PMF.bind_const, Tape.run_tape, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
  | lk i =>
    simp only [stepF, stepN, lkS, evν, evg]
    split_ifs with hk
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩ <;>
        simp only [PMF.pure_map, Option.getD_some, map_const']
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
      · simp only [PMF.pure_map, Option.getD_some, map_const']
      · simp only
        rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
        congr 1; funext t
        simp only [Function.comp]
        split <;> rfl
      · simp only [PMF.pure_map, Option.getD_some, map_const']
  | ext i =>
    have hk : ¬ i ≤ k := by have : k < i := he; omega
    simp only [stepF, stepN, extS, evν, evg, if_neg hk]
    rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
    · simp only [PMF.pure_map, Option.getD_some, map_const']
    · simp only
      rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
    · simp only [PMF.pure_map, Option.getD_some, map_const']
@[reducible] def segU : List (Ev P.Lab) → Type
  | [] => Unit
  | e :: l => evU P e × segU l
noncomputable def segν : (l : List (Ev P.Lab)) → PMF (segU P l)
  | [] => PMF.pure ()
  | e :: l => (evν P e).bind fun u => (segν l).map fun v => (u, v)
noncomputable def segg : (l : List (Ev P.Lab)) → P.St → segU P l → P.St
  | [] => fun ω _ => ω
  | e :: l => fun ω z => segg l (evg P k O e ω z.1) z.2
theorem runF_tape (l : List (Ev P.Lab)) (hl : ∀ e ∈ l, e.tok k) (ω : P.St) :
    runF P k O l ω = (segν P l).map (segg P k O l ω) := by
  induction l generalizing ω with
  | nil => simp only [runF, segν, PMF.pure_map, segg]
  | cons e l ih =>
    simp only [runF, segν, segg]
    rw [stepF_tape P k O e (hl e (List.mem_cons_self ..)), PMF.bind_map, PMF.map_bind]
    congr 1; funext u
    simp only [Function.comp]
    rw [ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')), PMF.map_comp]
    rfl
end tape
section congr
variable (P : WPar w K m₁ m₂)
theorem detRun_congr {M : Machine w K} {τ b c : ℕ} (hQ : QueriesWithin M τ b c) {O O' : Oracle w}
    (hO : ∀ x, (x 2 : ℕ) = τ → O x = O' x) : Tape.detRun M O = Tape.detRun M O' := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih =>
    funext t r mem
    rw [Tape.detRun, Tape.detRun]
    split <;> rename_i heq
    · rfl
    · rw [ih]
    · rw [ih]
    · rw [ih]
    · rw [ih, hO _ (hQ r _ _ heq).1]
theorem stepN_congr (k X : ℕ) {O O' : Oracle w} (hR : ∀ i, i ≠ X → (P.M i).run O = (P.M i).run O')
    (e : Ev P.Lab) (he : e.off X) : stepN P k O e = stepN P k O' e := by
  cases e with
  | env l => rfl
  | mrg i => rfl
  | bld i => funext ω; simp only [stepN, bldS, hR i he]
  | lk i => funext ω; simp only [stepN, lkS, hR i he]
  | ext i => funext ω; simp only [stepN, extS, hR i he]
theorem evg_congr (k X : ℕ) {O O' : Oracle w}
    (hD : ∀ i, i ≠ X → Tape.detRun (P.M i) O = Tape.detRun (P.M i) O')
    (e : Ev P.Lab) (he : e.off X) : evg P k O e = evg P k O' e := by
  cases e with
  | env l => rfl
  | mrg i => rfl
  | bld i => funext ω u; simp only [evg, hD i he]
  | lk i => funext ω u; simp only [evg, hD i he]
  | ext i => funext ω u; simp only [evg, hD i he]
theorem segg_congr (k X : ℕ) {O O' : Oracle w}
    (hD : ∀ i, i ≠ X → Tape.detRun (P.M i) O = Tape.detRun (P.M i) O') :
    ∀ l : List (Ev P.Lab), (∀ e ∈ l, e.off X) → segg P k O l = segg P k O' l
  | [], _ => rfl
  | e :: l, hl => by
    funext ω z
    simp only [segg, evg_congr P k X hD e (hl e (List.mem_cons_self ..)),
      segg_congr k X hD l fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
theorem runF_congr (k X : ℕ) {O O' : Oracle w} (hR : ∀ i, i ≠ X → (P.M i).run O = (P.M i).run O') :
    ∀ l : List (Ev P.Lab), (∀ e ∈ l, e.off X) → runF P k O l = runF P k O' l
  | [], _ => rfl
  | e :: l, hl => by
    funext ω
    simp only [runF, stepF, stepN_congr P k X hR e (hl e (List.mem_cons_self ..)),
      runF_congr k X hR l fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
theorem le_iff_succ {i k : ℕ} (h : i ≠ k + 1) : (i ≤ k) = (i ≤ k + 1) := propext (by omega)
theorem stepN_mode (k : ℕ) (O : Oracle w) (e : Ev P.Lab) (he : e.off (k + 1)) :
    stepN P k O e = stepN P (k + 1) O e := by
  cases e with
  | env l => rfl
  | mrg i => rfl
  | bld i => funext ω; simp only [stepN, bldS, le_iff_succ he]
  | lk i => funext ω; simp only [stepN, lkS, le_iff_succ he]
  | ext i => funext ω; simp only [stepN, extS, le_iff_succ he]
theorem evg_mode (k : ℕ) (O : Oracle w) (e : Ev P.Lab) (he : e.off (k + 1)) :
    evg P k O e = evg P (k + 1) O e := by
  cases e with
  | env l => rfl
  | mrg i => rfl
  | bld i => funext ω u; simp only [evg, le_iff_succ he]
  | lk i => funext ω u; simp only [evg, le_iff_succ he]
  | ext i => rfl
theorem segg_mode (k : ℕ) (O : Oracle w) :
    ∀ l : List (Ev P.Lab), (∀ e ∈ l, e.off (k + 1)) → segg P k O l = segg P (k + 1) O l
  | [], _ => rfl
  | e :: l, hl => by
    funext ω z
    simp only [segg, evg_mode P k O e (hl e (List.mem_cons_self ..)),
      segg_mode k O l fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
theorem runF_mode (k : ℕ) (O : Oracle w) :
    ∀ l : List (Ev P.Lab), (∀ e ∈ l, e.off (k + 1)) → runF P k O l = runF P (k + 1) O l
  | [], _ => rfl
  | e :: l, hl => by
    funext ω
    simp only [runF, stepF, stepN_mode P k O e (hl e (List.mem_cons_self ..)),
      runF_mode k O l fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
end congr
section life
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
def lifeE {Lab : Type} (segs : ℕ → List (Ev Lab)) (e : Ev Lab) : ℕ → ℕ → List (Ev Lab)
  | _, 0 => []
  | j, T + 1 => segs j ++ e :: lifeE segs e (j + 1) T
theorem isX_off {X : ℕ} (e : Ev P.Lab) (he : e.off X) : e.isX X = false := by
  cases e <;> simp_all [Ev.isX, Ev.off]
theorem toS_off {X : ℕ} (e : Ev P.Lab) (he : e.off X) : toS P k O X e = liftF P k O e := by
  simp only [toS, isX_off P e he]; rfl
theorem toS_X (X : ℕ) (e : Ev P.Lab) (he : e.isX X = true) : toS P k O X e = stepN P k O e := by
  simp only [toS, he]; rfl
theorem lifeE_map (X : ℕ) (segs : ℕ → List (Ev P.Lab)) (hs : ∀ j, ∀ e ∈ segs j, e.off X) :
    ∀ j T, (lifeE segs (.lk X) j T).map (toS P k O X) =
      lifeL (fun j => (segs j).map (liftF P k O)) (stepN P k O (.lk X)) j T
  | _, 0 => rfl
  | j, T + 1 => by
    simp only [lifeE, lifeL, List.map_append, List.map_cons, lifeE_map X segs hs (j + 1) T,
      toS_X P k O X (.lk X) (by simp [Ev.isX])]
    congr 1
    exact List.map_congr_left fun e he => toS_off P k O e (hs j e he)
theorem world_split (X T : ℕ) (pre post : List (Ev P.Lab)) (segs : ℕ → List (Ev P.Lab))
    (hs : ∀ j, ∀ e ∈ segs j, e.off X) {β : Type} (Kf : P.St → PMF (Option β)) (hK : DeadK P Kf)
    (ω₀ : P.St) :
    (runF P k O (pre ++ (Ev.bld X :: (lifeE segs (Ev.lk X) 0 T ++ [Ev.ext X])) ++ post) ω₀).bind Kf =
      (runF P k O pre ω₀).bind fun p =>
        (runS (stepN P k O (.bld X) :: (lifeL (fun j => (segs j).map (liftF P k O))
          (stepN P k O (.lk X)) 0 T ++ [stepN P k O (.ext X)])) p).bind
          (oB fun q => (runF P k O post q).bind Kf) := by
  rw [runF_append, runF_append, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext p
  rw [runF_toS P k O X _ _ (runF_deadK P k O Kf hK post)]
  congr 2
  simp only [List.map_cons, List.map_append, List.map_nil, lifeE_map P k O X segs hs,
    toS_X P k O X (.bld X) (by simp [Ev.isX]), toS_X P k O X (.ext X) (by simp [Ev.isX])]
noncomputable def EX (X : ℕ) (segs : ℕ → List (Ev P.Lab)) :
    Env w (P.St × List (Option (Word w))) (Σ j, segU P (segs j)) :=
  (envOf (fun j => segU P (segs j)) (fun j => segν P (segs j)) (fun j => segg P k O (segs j))
    (fun ω => P.qry X ω.r) (fun ω a => { ω with r := P.rcv X ω.r a })).guarded
def s0X (X : ℕ) (ω : P.St) (tb : Trace) : P.St × List (Option (Word w)) :=
  ({ ω with
    r := P.rcvB X ω.r tb
    inp := Function.update ω.inp X zArr }, [])
noncomputable def finX (X : ℕ) (s : P.St × List (Option (Word w))) (z : OutcomeX w (P.n X) m₁ m₂) :
    P.St :=
  finW P X (mkX P X s.1 s.2 .emp) z
theorem mkX_sl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl X = s := Function.update_self _ _ _
theorem mkX_gl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl X = L := Function.update_self _ _ _
theorem gq_mkX_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    gq P X (mkX P X ω L s) = guardQ (P.qry X ω.r) L := by
  simp only [gq, mkX_gl_self]; rfl
theorem lkR_mkX_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (x : XSt w K m₁ m₂) (r' : Regs w K) (mem' : Mem w) (tr : Trace) :
    lkR P X (mkX P X ω L s) x r' mem' tr =
      mkX P X { ω with r := P.rcv X ω.r (combAnswer x.S₁ x.S₂ (guardQ (P.qry X ω.r) L) (answer r'), tr) }
        (L ++ [P.qry X ω.r]) (.real ⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (guardQ (P.qry X ω.r) L) (answer r'), tr)]⟩) := by
  rw [lkR, gq_mkX_self, mkX_gl_self]
  simp only [mkX, Function.update_idem]
theorem lkI_mkX_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (I : ℕ → Elem w) (Lt : List Trace) (h : LHist w) (Q : List (Option (Word w))) :
    lkI P X (mkX P X ω L s) I Lt h Q =
      mkX P X { ω with r := P.rcv X ω.r (idealAnswer (rsA (P.n X) I) (guardQ (P.qry X ω.r) L),
          Lt.getD (h.length + 1) []) }
        (L ++ [P.qry X ω.r]) (.ideal I Lt
          (h ++ [(idealAnswer (rsA (P.n X) I) (guardQ (P.qry X ω.r) L), Lt.getD (h.length + 1) [])])
          (Q ++ [guardQ (P.qry X ω.r) L])) := by
  rw [lkI, gq_mkX_self, mkX_gl_self]
  simp only [mkX, Function.update_idem]
theorem finW_mkX_slot (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s s' : Slot w K m₁ m₂)
    (z : OutcomeX w (P.n X) m₁ m₂) : finW P X (mkX P X ω L s) z = finW P X (mkX P X ω L s') z := by
  simp only [finW, mkX, Function.update_idem]
theorem hseg_X (X : ℕ) (segs : ℕ → List (Ev P.Lab)) (hs : ∀ j, ∀ e ∈ segs j, e.off X ∧ e.tok k)
    (j : ℕ) (s : P.St × List (Option (Word w))) (sX : Slot w K m₁ m₂) :
    runS ((segs j).map (liftF P k O)) (mkX P X s.1 s.2 sX) =
      ((EX P k O X segs).ν j).map fun u => some (mkX P X ((EX P k O X segs).g j s u).1
        ((EX P k O X segs).g j s u).2 sX) := by
  rw [runS_lift, runF_frame P k O X _ (fun e he => (hs j e he).1),
    runF_tape P k O _ (fun e he => (hs j e he).2), PMF.map_comp, PMF.map_comp]
  simp only [EX, Env.guarded, envOf, PMF.map_comp]
  congr 1; funext u
  simp only [Function.comp_apply]
  rw [dif_pos trivial]
theorem life_real (X T : ℕ) (hX : k < X) (segs : ℕ → List (Ev P.Lab))
    (hs : ∀ j, ∀ e ∈ segs j, e.off X ∧ e.tok k) (ω : P.St) (I : Fin (P.n X) → Elem w)
    (π : Equiv.Perm (Fin (P.n X))) (hI : rsA (P.n X) (ω.inp X) = I ∘ ⇑π) :
    runS (stepN P k O (.bld X) :: (lifeL (fun j => (segs j).map (liftF P k O))
        (stepN P k O (.lk X)) 0 T ++ [stepN P k O (.ext X)])) ω =
      (lazyWithX m₁ m₂ (EX P k O X segs) (s0X P X ω) (P.M X) (P.fu X) O I T π).map
        (Option.map fun z => finX P X z.2 z.1) := by
  have hk : ¬ X ≤ k := by omega
  refine real_split (EX P k O X segs) (P.M X) (P.fu X) O (mkR P X) (finX P X)
    (fun j => (segs j).map (liftF P k O)) (stepN P k O (.lk X)) (stepN P k O (.ext X)) ?_ ?_ ?_
    (s0X P X ω) I π _ ω ?_ T
  · intro j s x
    exact hseg_X P k O X segs hs j s (.real x)
  · intro s x
    show lkS P k O X (mkX P X s.1 s.2 (.real x)) = _
    rw [lkS, if_neg hk, mkX_sl_self]
    dsimp only
    rw [gq_mkX_self]
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · rfl
    · simp only [lkR_mkX_self]; rfl
  · intro s x
    show extS P k O X (mkX P X s.1 s.2 (.real x)) = _
    rw [extS, if_neg hk, mkX_sl_self]
    dsimp only
    congr 1; funext o
    rcases o with _ | ⟨_, mem3, te⟩
    · rfl
    · simp only [finX]; rw [finW_mkX_slot P X _ _ _ .emp]
  · show bldS P k O X ω = _
    rw [bldS, if_neg hk, hI]
    congr 1
theorem life_ideal (X : ℕ) (hX : X ≤ k) (segs : ℕ → List (Ev P.Lab))
    (hs : ∀ j, ∀ e ∈ segs j, e.off X ∧ e.tok k) (ω : P.St) (I : Fin (P.n X) → Elem w)
    (hI : rsA (P.n X) (ω.inp X) = I) :
    runS (stepN P k O (.bld X) :: (lifeL (fun j => (segs j).map (liftF P k O))
        (stepN P k O (.lk X)) 0 (P.Tl X) ++ [stepN P k O (.ext X)])) ω =
      (lazyIdealX m₁ m₂ (P.Sim X) (P.κ X) (EX P k O X segs) (s0X P X ω) I (P.Tl X)).map
        (Option.map fun z => finX P X z.2 z.1) := by
  refine ideal_split (EX P k O X segs) (P.Sim X) (P.κ X) (mkI P X) (finX P X)
    (fun j => (segs j).map (liftF P k O)) (stepN P k O (.lk X)) (stepN P k O (.ext X)) ?_ ?_
    (P.Tl X) ?_ (s0X P X ω) I _ ω ?_
  · intro j s y
    exact hseg_X P k O X segs hs j s _
  · intro s y
    show lkS P k O X (mkX P X s.1 s.2 _) = _
    rw [lkS, if_pos hX, mkX_sl_self]
    dsimp only
    rw [lkI_mkX_self, rsA_extA]
    rfl
  · intro s y
    show extS P k O X (mkX P X s.1 s.2 _) = _
    rw [extS, if_pos hX, mkX_sl_self]
    dsimp only
    rw [extI, rsA_extA]
    congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂; congr 1; funext σ
    simp only [finX]; rw [finW_mkX_slot P X _ _ _ .emp]
  · show bldS P k O X ω = _
    rw [bldS, if_pos hX]
    congr 1; funext L
    simp only [bldI, hI]
    rfl
end life
section use
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
def setX (X : ℕ) (ω : P.St) (a : Fin (P.n X) → Elem w) : P.St :=
  { ω with inp := Function.update ω.inp X (extA a) }
theorem rsA_setX (X : ℕ) (ω : P.St) (a : Fin (P.n X) → Elem w) :
    rsA (P.n X) ((setX P X ω a).inp X) = a := by
  simp only [setX, Function.update_self, rsA_extA]
theorem s0X_setX (X : ℕ) (ω : P.St) (a : Fin (P.n X) → Elem w) : s0X P X (setX P X ω a) = s0X P X ω := by
  funext tb; simp only [s0X, setX, Function.update_idem]
theorem valid_X (X : ℕ) (segs : ℕ → List (Ev P.Lab)) (I : Fin (P.n X) → Elem w) (hD : DistinctKeys I)
    (ω : P.St) (t : Trace) {T : ℕ} (ρ : Fin T → Σ j, segU P (segs j)) :
    Valid (envAdv (EX P k O X segs) I 0 (s0X P X ω t) ρ) :=
  valid_guarded _ I hD 0 _ ρ
theorem EX_congr (X : ℕ) {O' : Oracle w}
    (hD : ∀ i, i ≠ X → Tape.detRun (P.M i) O = Tape.detRun (P.M i) O')
    (segs : ℕ → List (Ev P.Lab)) (hs : ∀ j, ∀ e ∈ segs j, e.off X) :
    EX P k O X segs = EX P k O' X segs := by
  have : (fun j => segg P k O (segs j)) = fun j => segg P k O' (segs j) := by
    funext j; exact segg_congr P k X hD (segs j) (hs j)
  simp only [EX, this]
theorem EX_mode (segs : ℕ → List (Ev P.Lab)) (hs : ∀ j, ∀ e ∈ segs j, e.off (k + 1)) :
    EX P k O (k + 1) segs = EX P (k + 1) O (k + 1) segs := by
  have : (fun j => segg P k O (segs j)) = fun j => segg P (k + 1) O (segs j) := by
    funext j; exact segg_mode P k O (segs j) (hs j)
  simp only [EX, this]
end use
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WHyb
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys Headline.WOram
variable {w K m₁ m₂ : ℕ}
theorem lazyWithX_comp {S U : Type} {n : ℕ} (E : Env w S U) (s0 : Trace → S) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (I : Fin n → Elem w) (T : ℕ) (π π' : Equiv.Perm (Fin n)) :
    lazyWithX m₁ m₂ E s0 M fuel O (I ∘ ⇑π) T π' = lazyWithX m₁ m₂ E s0 M fuel O I T (π * π') := by
  simp only [lazyWithX, Equiv.Perm.coe_mul, Function.comp_assoc]
theorem lazyWithX_comp' {S U : Type} {n : ℕ} (E : Env w S U) (s0 : Trace → S) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (I : Fin n → Elem w) (T : ℕ) (π π' : Equiv.Perm (Fin n)) :
    lazyWithX m₁ m₂ E s0 M fuel O (fun x => I (π x)) T π' = lazyWithX m₁ m₂ E s0 M fuel O I T (π * π') :=
  lazyWithX_comp E s0 M fuel O I T π π'
theorem avg_mul {n : ℕ} {β : Type} (G : Equiv.Perm (Fin n) → PMF β) :
    ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π' => G (π * π')) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind G := by
  rw [show (fun π : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π' => G (π * π')) =
      fun _ => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind G from
    funext fun π => Headline.CircBS.mulL_avg π G]
  exact PMF.bind_const _ _
theorem distinct_comp {n : ℕ} (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (h : DistinctKeys I) :
    DistinctKeys (I ∘ ⇑π) := by
  intro i j k v v' hi hj
  exact π.injective (h (π i) (π j) k v v' hi hj)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem world_step (P : WPar w K m₁ m₂) (k : ℕ) {τ : ℕ} {ε : ℝ}
    (hH : HybOK (P.n (k + 1)) (P.M (k + 1)) (P.fu (k + 1)) (P.Sim (k + 1)) (P.κ (k + 1)) τ ε)
    (pre post : List (Ev P.Lab)) (segs : ℕ → List (Ev P.Lab))
    (hpo : ∀ e ∈ pre, e.off (k + 1)) (hpp : ∀ e ∈ post, e.off (k + 1))
    (hs : ∀ j, ∀ e ∈ segs j, e.off (k + 1) ∧ e.tok k)
    (ω₀ : P.St) {β : Type} (F : P.R → β)
    (pre' : Oracle w → PMF P.St) (I : Oracle w → P.St → Fin (P.n (k + 1)) → Elem w)
    (hpre : ∀ O, runF P k O pre ω₀ = (pre' O).bind fun p =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n (k + 1))))).map
        fun (π : Equiv.Perm (Fin (P.n (k + 1)))) => setX P (k + 1) p (I O p ∘ ⇑π))
    (hDK : ∀ O, ∀ p ∈ (pre' O).support, DistinctKeys (I O p))
    (hag : ∀ O O', (∀ x, (x 2 : ℕ) ≠ τ → O x = O' x) → pre' O = pre' O' ∧ I O = I O' ∧
      ∀ i, i ≠ k + 1 → (P.M i).run O = (P.M i).run O' ∧
        Tape.detRun (P.M i) O = Tape.detRun (P.M i) O') :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world P k O (pre ++ (Ev.bld (k + 1) :: (lifeE segs (Ev.lk (k + 1)) 0 (P.Tl (k + 1)) ++
          [Ev.ext (k + 1)])) ++ post) ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world P (k + 1) O (pre ++ (Ev.bld (k + 1) :: (lifeE segs (Ev.lk (k + 1)) 0 (P.Tl (k + 1)) ++
          [Ev.ext (k + 1)])) ++ post) ω₀ F) ε := by
  have hso : ∀ j, ∀ e ∈ segs j, e.off (k + 1) := fun j e he => (hs j e he).1
  have hs' : ∀ j, ∀ e ∈ segs j, e.off (k + 1) ∧ e.tok (k + 1) := by
    intro j e he
    refine ⟨(hs j e he).1, ?_⟩
    have h1 := (hs j e he).1
    have h2 := (hs j e he).2
    cases e with
    | ext i => simp only [Ev.off, Ev.tok] at h1 h2 ⊢; omega
    | _ => trivial
  let Kc : Oracle w → P.St × List (Option (Word w)) → OutcomeX w (P.n (k + 1)) m₁ m₂ →
      PMF (Option (β × Bool)) := fun O s z => (runF P k O post (finX P (k + 1) s z)).bind (outW P F)
  let pre'' : Oracle w → PMF (P.St × Equiv.Perm (Fin (P.n (k + 1)))) := fun O =>
    (pre' O).bind fun p => (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n (k + 1))))).map fun π => (p, π)
  have key := hH pre'' (fun O _ => EX P k O (k + 1) segs) (fun _ z => s0X P (k + 1) z.1)
    (fun O z => I O z.1 ∘ ⇑z.2) (fun O _ => oB fun z => Kc O z.2 z.1) (P.Tl (k + 1)) ?_ ?_
  rotate_left
  · intro O O' hO
    obtain ⟨e1, e2, e3⟩ := hag O O' hO
    refine ⟨by simp only [pre'', e1], ?_, rfl, by simp only [e2], ?_⟩
    · funext z
      exact EX_congr P k O (k + 1) (fun i hi => (e3 i hi).2) segs hso
    · funext z o
      simp only [Kc, runF_congr P k (k + 1) (fun i hi => (e3 i hi).1) post hpp]
  · intro O z hz ρ t
    refine valid_X P k O (k + 1) segs _ (distinct_comp _ _ (hDK O z.1 ?_)) z.1 t ρ
    exact mem_support_pair hz
  convert key using 2
  ·
    funext O
    simp only [world]
    rw [world_split P k O (k + 1) (P.Tl (k + 1)) pre post segs hso (outW P F) (outW_deadK P F) ω₀,
      hpre O, PMF.bind_bind]
    simp only [pre'', PMF.bind_bind, PMF.bind_map]
    congr 1; funext p
    simp only [Function.comp_def]
    simp only [lazyWithX_comp']
    refine Eq.trans ?_ (avg_mul fun π'' => (lazyWithX m₁ m₂ (EX P k O (k + 1) segs) (s0X P (k + 1) p)
      (P.M (k + 1)) (P.fu (k + 1)) O (I O p) (P.Tl (k + 1)) π'').bind (oB fun z => Kc O z.2 z.1)).symm
    congr 1; funext π
    rw [show (setX P (k + 1) p fun x => I O p (π x)) = setX P (k + 1) p (I O p ∘ ⇑π) from rfl]
    rw [life_real P k O (k + 1) (P.Tl (k + 1)) (Nat.lt_succ_self k) segs hs _ (I O p) π
      (rsA_setX P (k + 1) p _), s0X_setX, oB_map]
  ·
    funext O
    simp only [world]
    rw [world_split P (k + 1) O (k + 1) (P.Tl (k + 1)) pre post segs hso (outW P F) (outW_deadK P F) ω₀,
      ← runF_mode P k O pre hpo, hpre O, PMF.bind_bind]
    simp only [pre'', PMF.bind_bind, PMF.bind_map]
    congr 1; funext p
    simp only [Function.comp_def]
    congr 1; funext π
    rw [life_ideal P (k + 1) O (k + 1) le_rfl segs hs' _ _ (rsA_setX P (k + 1) p _),
      s0X_setX, oB_map, ← EX_mode P k O segs hso]
    congr 1; funext o
    rcases o with _ | z
    · rfl
    · simp only [oB, Kc, runF_mode P k O post hpp]
section decomp
variable {Lab : Type} (X : ℕ)
theorem off_of_isX (e : Ev Lab) (h : e.isX X = false) : e.off X := by
  cases e <;> simp_all [Ev.isX, Ev.off]
theorem split_first : ∀ (l : List (Ev Lab)) (e : Ev Lab) (rest : List (Ev Lab)),
    l.filter (Ev.isX X) = e :: rest →
    ∃ a b, l = a ++ e :: b ∧ (∀ x ∈ a, x.isX X = false) ∧ b.filter (Ev.isX X) = rest
  | [], e, rest, h => by simp at h
  | x :: l, e, rest, h => by
    by_cases hx : x.isX X = true
    · rw [List.filter_cons_of_pos hx] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨[], l, rfl, by simp, rfl⟩
    · rw [List.filter_cons_of_neg hx] at h
      obtain ⟨a, b, rfl, ha, hb⟩ := split_first l e rest h
      refine ⟨x :: a, b, rfl, ?_, hb⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hx
      · exact ha y hy
def Adj (l : List (Ev Lab)) : Prop :=
  ∀ a b, l = a ++ Ev.ext X :: b → ∃ h : a ≠ [], (a.getLast h).isX X = true
theorem adj_tail (a b : List (Ev Lab)) (y : Ev Lab) (hy : y ≠ Ev.ext X) (h : Adj X (a ++ y :: b)) :
    Adj X (y :: b) := by
  intro a0 b0 h0
  have ha0 : a0 ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.cons.injEq] at h0
    exact hy h0.1
  have H := h (a ++ a0) b0 (by rw [h0, List.append_assoc])
  rcases H with ⟨hne, hl⟩
  exact ⟨ha0, by rwa [List.getLast_append_of_ne_nil _ ha0] at hl⟩
theorem lifeE_congr (segs segs' : ℕ → List (Ev Lab)) (e : Ev Lab) :
    ∀ T j, (∀ j', j ≤ j' → segs j' = segs' j') → lifeE segs e j T = lifeE segs' e j T
  | 0, _, _ => rfl
  | T + 1, j, h => by
    simp only [lifeE, h j le_rfl, lifeE_congr segs segs' e T (j + 1) fun j' hj' => h j' (by omega)]
theorem mid_split : ∀ (T j : ℕ) (y : Ev Lab) (l : List (Ev Lab)), y.isX X = true →
    l.filter (Ev.isX X) = List.replicate T (Ev.lk X) ++ [Ev.ext X] → Adj X (y :: l) →
    ∃ (segs : ℕ → List (Ev Lab)) (post : List (Ev Lab)),
      l = lifeE segs (Ev.lk X) j T ++ Ev.ext X :: post ∧
      (∀ j', ∀ e ∈ segs j', e.isX X = false) ∧ ∀ e ∈ post, e.isX X = false
  | 0, j, y, l, hy, hf, ha => by
    obtain ⟨a, b, rfl, ha', hb⟩ := split_first X l (Ev.ext X) [] (by simpa using hf)
    have hnil : a = [] := by
      by_contra hne
      obtain ⟨hne0, hl⟩ := ha (y :: a) b rfl
      rw [List.getLast_cons hne] at hl
      have := ha' _ (List.getLast_mem hne)
      rw [hl] at this; exact absurd this (by simp)
    subst hnil
    refine ⟨fun _ => [], b, rfl, by simp, ?_⟩
    intro e he
    have := List.filter_eq_nil_iff.mp hb e he
    simpa using this
  | T + 1, j, y, l, hy, hf, ha => by
    obtain ⟨a, b, rfl, ha', hb⟩ := split_first X l (Ev.lk X) (List.replicate T (Ev.lk X) ++ [Ev.ext X])
      (by simpa [List.replicate_succ] using hf)
    have hadj : Adj X (Ev.lk X :: b) :=
      adj_tail X (y :: a) b (Ev.lk X) (by simp) (by simpa using ha)
    obtain ⟨segs, post, hb', hs, hp⟩ := mid_split T (j + 1) (Ev.lk X) b (by simp [Ev.isX]) hb hadj
    refine ⟨fun j' => if j' = j then a else segs j', post, ?_, ?_, hp⟩
    · rw [hb', lifeE, lifeE_congr (fun j' => if j' = j then a else segs j') segs (Ev.lk X) T (j + 1)
        fun j' hj' => if_neg (by omega)]
      simp only [if_pos, List.append_assoc, List.cons_append]
    · intro j' e he
      by_cases hj : j' = j
      · simp only [hj, if_pos] at he; exact ha' e he
      · simp only [hj, if_false] at he; exact hs j' e he
theorem decomp (l : List (Ev Lab)) (T : ℕ)
    (hf : l.filter (Ev.isX X) = Ev.bld X :: (List.replicate T (Ev.lk X) ++ [Ev.ext X]))
    (ha : Adj X l) :
    ∃ (pre : List (Ev Lab)) (segs : ℕ → List (Ev Lab)) (post : List (Ev Lab)),
      l = pre ++ (Ev.bld X :: (lifeE segs (Ev.lk X) 0 T ++ [Ev.ext X])) ++ post ∧
      (∀ e ∈ pre, e.off X) ∧ (∀ j, ∀ e ∈ segs j, e.off X) ∧ ∀ e ∈ post, e.off X := by
  obtain ⟨a, b, rfl, ha', hb⟩ := split_first X l (Ev.bld X) _ hf
  obtain ⟨segs, post, rfl, hs, hp⟩ := mid_split X T 0 (Ev.bld X) b (by simp [Ev.isX]) hb
    (adj_tail X a b (Ev.bld X) (by simp) ha)
  refine ⟨a, segs, post, by simp, fun e he => off_of_isX X e (ha' e he),
    fun j e he => off_of_isX X e (hs j e he), fun e he => off_of_isX X e (hp e he)⟩
end decomp
theorem chain {α : Type} (W : ℕ → PMF α) (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    ∀ n, (∀ k < n, Close (W k) (W (k + 1)) (ε (k + 1))) →
      Close (W 0) (W n) (∑ k ∈ Finset.range n, ε (k + 1))
  | 0, _ => by simpa using OblivRAMLib.close_refl (W 0) le_rfl
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact OblivRAMLib.close_trans (chain W ε hε n fun k hk => h k (by omega)) (h n (by omega))
end Headline.WHyb
end
section
set_option autoImplicit false
namespace Headline.WHoist
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys Headline.WOram
variable {w K m₁ m₂ : ℕ}
def permA (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : ℕ → Elem w) : ℕ → Elem w :=
  fun j => if h : j < n then a (σ ⟨j, h⟩) else a j
theorem permA_extA {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Elem w) :
    permA n σ (extA a) = extA (a ∘ ⇑σ) := by
  funext j
  by_cases h : j < n
  · simp [permA, extA, h]
  · simp [permA, extA, h]
theorem permA_zArr {n : ℕ} (σ : Equiv.Perm (Fin n)) : permA n σ (zArr (w := w)) = zArr := by
  funext j; simp only [permA, zArr]; split_ifs <;> rfl
def actO (n : ℕ → ℕ) (i : ℕ) (σ : Equiv.Perm (Fin (n i))) (out : ℕ → ℕ → Elem w) : ℕ → ℕ → Elem w :=
  Function.update out i (permA (n i) σ (out i))
theorem actO_zero (n : ℕ → ℕ) (i : ℕ) (σ : Equiv.Perm (Fin (n i))) :
    actO n i σ (fun _ => (zArr : ℕ → Elem w)) = fun _ => zArr := by
  simp only [actO, permA_zArr]
  exact Function.update_eq_self _ _
section act
variable (P : WPar w K m₁ m₂)
def actW (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (ω : P.St) : P.St := { ω with out := actO P.n i σ ω.out }
def EqC (k i : ℕ) : Ev P.Lab → Prop
  | .mrg j => ∀ (σ : Equiv.Perm (Fin (P.n i))) r out u, P.mG j r (actO P.n i σ out) u = P.mG j r out u
  | .ext j => j = i → j ≤ k
  | _ => True
theorem setInp_actW (i j : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (ω : P.St) (a : Fin (P.n j) → Elem w) :
    setInp P j (actW P i σ ω) a = actW P i σ (setInp P j ω a) := by
  simp only [setInp, actW, actO_zero]
theorem finW_actW_ne {i j : ℕ} (h : j ≠ i) (σ : Equiv.Perm (Fin (P.n i))) (ω : P.St)
    (z : OutcomeX w (P.n j) m₁ m₂) : finW P j (actW P i σ ω) z = actW P i σ (finW P j ω z) := by
  simp only [finW, actW, actO, Function.update_of_ne (Ne.symm h)]
  rw [Function.update_comm (Ne.symm h)]
theorem finW_actW_self (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (ω : P.St)
    (z : OutcomeX w (P.n i) m₁ m₂) : finW P i (actW P i σ ω) z = finW P i ω z := by
  simp only [finW, actW, actO, Function.update_idem]
theorem actW_finW_self (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (ω : P.St) (a : Trace)
    (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (h : LHist w) (tab : Fin (P.n i) → Elem w) (te : Trace) :
    actW P i σ (finW P i ω (a, S₁, S₂, h, tab, te)) = finW P i ω (a, S₁, S₂, h, tab ∘ ⇑σ, te) := by
  simp only [finW, actW, actO, Function.update_idem, Function.update_self, permA_extA]
theorem map_mulRight {n : ℕ} {β : Type} (σ : Equiv.Perm (Fin n)) (G : Equiv.Perm (Fin n) → β) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ' => G (σ' * σ)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map G := by
  rw [show (fun σ' => G (σ' * σ)) = G ∘ ⇑(Equiv.mulRight σ) from rfl]
  exact PerfORAM.map_uniform_equiv (Equiv.mulRight σ) G
theorem map_ext' {α β : Type} (p : PMF α) {f g : α → β} (h : ∀ a, f a = g a) : p.map f = p.map g := by
  rw [funext h]
variable (k : ℕ) (O : Oracle w)
theorem stepN_equi (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (e : Ev P.Lab) (he : EqC P k i e)
    (ω : P.St) : stepN P k O e (actW P i σ ω) = (stepN P k O e ω).map (Option.map (actW P i σ)) := by
  have hsl : (actW P i σ ω).sl = ω.sl := rfl
  cases e with
  | env l => simp only [stepN, PMF.map_comp]; rfl
  | mrg j =>
    have hm : ∀ u, P.mG j (actW P i σ ω).r (actW P i σ ω).out u = P.mG j ω.r ω.out u := fun u => he σ _ _ u
    simp only [stepN, PMF.map_comp]
    congr 1; funext u
    simp only [Function.comp, Option.map_some, hm, setInp_actW]
  | bld j =>
    simp only [stepN, bldS]
    split_ifs
    · rw [PMF.map_comp]; rfl
    · rw [PMF.map_comp]
      congr 1; funext o
      rcases o with _ | ⟨r1, mem1, tb⟩ <;> rfl
  | lk j =>
    simp only [stepN, lkS, hsl]
    split_ifs
    · rcases ω.sl j with _ | x | ⟨I, L, h, Q⟩ <;> first | rfl | (simp only [PMF.pure_map, Option.map_some]; done) | (simp only [PMF.pure_map, Option.map_some]; rfl)
    · rcases ω.sl j with _ | x | ⟨I, L, h, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · dsimp only
        rw [PMF.map_comp]
        refine map_ext' _ fun o => ?_
        rcases o with _ | ⟨r', mem', tr⟩ <;> rfl
      · simp only [PMF.pure_map, Option.map_some]
  | ext j =>
    by_cases hji : j = i
    · subst hji
      have hk : j ≤ k := he rfl
      simp only [stepN, extS, if_pos hk, hsl]
      rcases ω.sl j with _ | x | ⟨I, L, h, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [extI, PMF.map_bind]
        congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂
        rw [PMF.map_comp]
        simp only [Function.comp_def, Option.map_some, finW_actW_self, actW_finW_self]
        exact (map_mulRight σ fun σ' => some (finW P j ω (L.getD 0 [],
          fun x => placeArr (rsA (P.n j) I) f.1 (σ₁ x), fun x => placeArr (rsA (P.n j) I) f.2 (σ₂ x), h,
          fun x => tableOf (rsA (P.n j) I) f Q (σ' x), L.getD (P.Tl j + 1) []))).symm
    · simp only [stepN, extS, hsl]
      split_ifs
      · rcases ω.sl j with _ | x | ⟨I, L, h, Q⟩
        · simp only [PMF.pure_map, Option.map_some]
        · simp only [PMF.pure_map, Option.map_some]
        · simp only [extI, PMF.map_bind]
          congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂
          rw [PMF.map_comp]
          congr 1; funext σ'
          simp only [Function.comp, Option.map_some, finW_actW_ne P hji]
      · rcases ω.sl j with _ | x | ⟨I, L, h, Q⟩
        · simp only [PMF.pure_map, Option.map_some]
        · dsimp only
          rw [PMF.map_comp]
          refine map_ext' _ fun o => ?_
          rcases o with _ | ⟨_, mem3, te⟩
          · rfl
          · simp only [Function.comp, Option.map_some, finW_actW_ne P hji]
        · simp only [PMF.pure_map, Option.map_some]
theorem stepF_equi (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (e : Ev P.Lab) (he : EqC P k i e)
    (ω : P.St) : stepF P k O e (actW P i σ ω) = (stepF P k O e ω).map (actW P i σ) := by
  rw [stepF, stepN_equi P k O i σ e he, stepF, PMF.map_comp, PMF.map_comp]
  congr 1; funext o
  rcases o with _ | ω' <;> rfl
theorem runF_equi (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) :
    ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, EqC P k i e) → ∀ ω : P.St,
      runF P k O l (actW P i σ ω) = (runF P k O l ω).map (actW P i σ)
  | [], _, ω => by simp only [runF, PMF.pure_map]
  | e :: l, hl, ω => by
    simp only [runF]
    rw [stepF_equi P k O i σ e (hl e (List.mem_cons_self ..)), PMF.bind_map, PMF.map_bind]
    congr 1; funext ω'
    exact runF_equi i σ l (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) ω'
theorem runF_inv (i : ℕ) (σ : Equiv.Perm (Fin (P.n i))) (l : List (Ev P.Lab))
    (hl : ∀ e ∈ l, EqC P k i e) (ω₀ : P.St) (h0 : ω₀.out = fun _ => zArr) :
    (runF P k O l ω₀).map (actW P i σ) = runF P k O l ω₀ := by
  rw [← runF_equi P k O i σ l hl ω₀]
  congr 1
  cases ω₀ with
  | mk r sl gl inp out flag dead =>
    simp only at h0; subst h0
    simp only [actW, actO_zero]
end act
section multi
variable (P : WPar w K m₁ m₂) {m : ℕ} (s : Fin m → ℕ)
def actTO (ts : List (Fin m)) (τ : (t : Fin m) → Equiv.Perm (Fin (P.n (s t))))
    (out : ℕ → ℕ → Elem w) : ℕ → ℕ → Elem w :=
  ts.foldr (fun t o => actO P.n (s t) (τ t) o) out
def actWT (ts : List (Fin m)) (τ : (t : Fin m) → Equiv.Perm (Fin (P.n (s t)))) (ω : P.St) : P.St :=
  { ω with out := actTO P s ts τ ω.out }
theorem map_actWT (D : PMF P.St) (h : ∀ t (σ : Equiv.Perm (Fin (P.n (s t)))), D.map (actW P (s t) σ) = D)
    (τ : (t : Fin m) → Equiv.Perm (Fin (P.n (s t)))) : ∀ ts, D.map (actWT P s ts τ) = D
  | [] => by
    rw [show actWT P s [] τ = id from funext fun ω => rfl, PMF.map_id]
  | t :: ts => by
    rw [show actWT P s (t :: ts) τ = actW P (s t) (τ t) ∘ actWT P s ts τ from rfl, ← PMF.map_comp,
      map_actWT D h τ ts, h]
theorem hoist (D : PMF P.St) (h : ∀ t (σ : Equiv.Perm (Fin (P.n (s t)))), D.map (actW P (s t) σ) = D) :
    D = D.bind fun ω => (PMF.uniformOfFintype ((t : Fin m) → Equiv.Perm (Fin (P.n (s t))))).map
      fun τ => actWT P s (List.finRange m) τ ω := by
  have e1 : D = (PMF.uniformOfFintype ((t : Fin m) → Equiv.Perm (Fin (P.n (s t))))).bind fun τ =>
      D.map (actWT P s (List.finRange m) τ) := by
    simp only [map_actWT P s D h, PMF.bind_const]
  conv_lhs => rw [e1]
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _
end multi
section hpre
variable (P : WPar w K m₁ m₂)
theorem distinct_iff {n : ℕ} (a : Fin n → Elem w) (π : Equiv.Perm (Fin n)) :
    DistinctKeys (a ∘ ⇑π) ↔ DistinctKeys a := by
  refine ⟨fun h => ?_, Headline.WHyb.distinct_comp a π⟩
  have := Headline.WHyb.distinct_comp _ π⁻¹ h
  simpa [Function.comp_def] using this
theorem gIn_comp {n : ℕ} (a : Fin n → Elem w) (π : Equiv.Perm (Fin n)) : gIn (a ∘ ⇑π) = gIn a ∘ ⇑π := by
  unfold gIn
  by_cases h : DistinctKeys a
  · rw [if_pos ((distinct_iff a π).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((distinct_iff a π).1 h')), if_neg h]; rfl
theorem badIn_comp {n : ℕ} (a : Fin n → Elem w) (π : Equiv.Perm (Fin n)) : badIn (a ∘ ⇑π) = badIn a := by
  unfold badIn
  by_cases h : DistinctKeys a
  · simp [h, (distinct_iff a π).2 h]
  · have h2 : ¬ DistinctKeys (a ∘ ⇑π) := fun h' => h ((distinct_iff a π).1 h')
    simp [h, h2]
def Ipre (X : ℕ) (p : P.St) : Fin (P.n X) → Elem w := rsA (P.n X) (p.inp X)
theorem setInp_comp (X : ℕ) (ω : P.St) (a : Fin (P.n X) → Elem w) (π : Equiv.Perm (Fin (P.n X))) :
    setInp P X ω (a ∘ ⇑π) = setX P X (setInp P X ω a) (Ipre P X (setInp P X ω a) ∘ ⇑π) := by
  simp only [Ipre, setInp, setX, Function.update_self, rsA_extA, Function.update_idem, gIn_comp,
    badIn_comp]
theorem Ipre_setInp (X : ℕ) (ω : P.St) (a : Fin (P.n X) → Elem w) : Ipre P X (setInp P X ω a) = gIn a := by
  simp only [Ipre, setInp, Function.update_self, rsA_extA]
noncomputable def preL (k X : ℕ) (O : Oracle w) (pre₀ : List (Ev P.Lab)) (ω₀ : P.St)
    (A : P.R → (ℕ → ℕ → Elem w) → Fin (P.n X) → Elem w) : PMF P.St :=
  (runF P k O pre₀ ω₀).map fun ω => setInp P X ω (A ω.r ω.out)
theorem hpre_of (k X : ℕ) (O : Oracle w) (pre₀ : List (Ev P.Lab)) (ω₀ : P.St)
    (h0 : ω₀.out = fun _ => zArr) {m : ℕ} (s : Fin m → ℕ)
    (heq : ∀ e ∈ pre₀, ∀ t, EqC P k (s t) e)
    (A : P.R → (ℕ → ℕ → Elem w) → Fin (P.n X) → Elem w)
    (hlaw : ∀ r out, ((PMF.uniformOfFintype ((t : Fin m) → Equiv.Perm (Fin (P.n (s t))))).bind fun τ =>
        (P.mν X).map fun u => P.mG X r (actTO P s (List.finRange m) τ out) u) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n X)))).map
        fun (π : Equiv.Perm (Fin (P.n X))) => A r out ∘ ⇑π) :
    runF P k O (pre₀ ++ [Ev.mrg X]) ω₀ = (preL P k X O pre₀ ω₀ A).bind fun p =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n X)))).map
        fun (π : Equiv.Perm (Fin (P.n X))) => setX P X p (Ipre P X p ∘ ⇑π) := by
  rw [runF_append]
  have hD := hoist P s (runF P k O pre₀ ω₀) fun t σ =>
    runF_inv P k O (s t) σ pre₀ (fun e he => heq e he t) ω₀ h0
  rw [hD, PMF.bind_bind, preL, PMF.bind_map]
  congr 1; funext ω
  simp only [Function.comp_def, PMF.bind_map]
  simp only [runF, PMF.bind_pure, stepF, stepN, PMF.map_comp]
  have e1 : ∀ τ : (t : Fin m) → Equiv.Perm (Fin (P.n (s t))),
      (P.mν X).map ((fun o => o.getD (kill P (actWT P s (List.finRange m) τ ω))) ∘ fun u =>
        some (setInp P X (actWT P s (List.finRange m) τ ω)
          (P.mG X (actWT P s (List.finRange m) τ ω).r (actWT P s (List.finRange m) τ ω).out u))) =
      ((P.mν X).map fun u => P.mG X ω.r (actTO P s (List.finRange m) τ ω.out) u).map
        (setInp P X ω) := by
    intro τ
    rw [PMF.map_comp]; rfl
  simp only [e1]
  rw [← PMF.map_bind, hlaw, PMF.map_comp]
  congr 1; funext π
  exact setInp_comp P X ω (A ω.r ω.out) π
theorem hDK_of (k X : ℕ) (O : Oracle w) (pre₀ : List (Ev P.Lab)) (ω₀ : P.St)
    (A : P.R → (ℕ → ℕ → Elem w) → Fin (P.n X) → Elem w) :
    ∀ p ∈ (preL P k X O pre₀ ω₀ A).support, DistinctKeys (Ipre P X p) := by
  intro p hp
  rw [preL, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  rw [Ipre_setInp]; exact gIn_distinct _
end hpre
def Ev.low {Lab : Type} (X : ℕ) : Ev Lab → Prop
  | .mrg i => i < X
  | .bld i => i < X
  | .lk i => i < X
  | .ext i => i < X
  | .env _ => True
section congr
variable (P : WPar w K m₁ m₂)
theorem stepN_low (k : ℕ) (O O' : Oracle w) (e : Ev P.Lab) (he : Ev.low (k + 1) e) :
    stepN P k O e = stepN P k O' e := by
  cases e with
  | env l => rfl
  | mrg i => rfl
  | bld i =>
    have h : i ≤ k := by have : i < k + 1 := he; omega
    funext ω; simp only [stepN, bldS, if_pos h]
  | lk i =>
    have h : i ≤ k := by have : i < k + 1 := he; omega
    funext ω; simp only [stepN, lkS, if_pos h]
  | ext i =>
    have h : i ≤ k := by have : i < k + 1 := he; omega
    funext ω; simp only [stepN, extS, if_pos h]
theorem pre_congr (k : ℕ) (O O' : Oracle w) :
    ∀ l : List (Ev P.Lab), (∀ e ∈ l, Ev.low (k + 1) e) → runF P k O l = runF P k O' l
  | [], _ => rfl
  | e :: l, hl => by
    funext ω
    simp only [runF, stepF, stepN_low P k O O' e (hl e (List.mem_cons_self ..)),
      pre_congr k O O' l fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
end congr
end Headline.WHoist
end
section
set_option autoImplicit false
namespace Headline.WChain
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys Headline.WOram Headline.WHoist
open Headline.WHyb
variable {w K m₁ m₂ : ℕ}
theorem split_uniq {α : Type} (x : α) : ∀ (a a' b b' : List α), a ++ x :: b = a' ++ x :: b' →
    x ∉ a → x ∉ a' → a = a' ∧ b = b'
  | [], [], b, b', h, _, _ => ⟨rfl, by simpa using h⟩
  | [], y :: a', b, b', h, _, ha' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) ha'
  | y :: a, [], b, b', h, ha, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) ha
  | y :: a, y' :: a', b, b', h, ha, ha' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2⟩ := split_uniq x a a' b b' h.2 (fun hx => ha (List.mem_cons_of_mem _ hx))
      (fun hx => ha' (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [h.1, e1], e2⟩
theorem mem_lifeE {Lab : Type} (segs : ℕ → List (Ev Lab)) (e e' : Ev Lab) :
    ∀ T j j', j ≤ j' → j' < j + T → e' ∈ segs j' → e' ∈ lifeE segs e j T
  | 0, _, _, h1, h2, _ => by omega
  | T + 1, j, j', h1, h2, h => by
    simp only [lifeE, List.mem_append, List.mem_cons]
    by_cases hj : j' = j
    · subst hj; exact Or.inl h
    · exact Or.inr (Or.inr (mem_lifeE segs e e' T (j + 1) j' (by omega) (by omega) h))
theorem mem_lifeE_inv {Lab : Type} (segs : ℕ → List (Ev Lab)) (e e' : Ev Lab) :
    ∀ T j, e' ∈ lifeE segs e j T → e' = e ∨ ∃ j', e' ∈ segs j'
  | 0, _, h => by simp [lifeE] at h
  | T + 1, j, h => by
    simp only [lifeE, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inr ⟨j, h⟩
    · exact Or.inl h
    · exact mem_lifeE_inv segs e e' T (j + 1) h
theorem lifeE_trunc {Lab : Type} (segs : ℕ → List (Ev Lab)) (e : Ev Lab) (B : ℕ) :
    ∀ T j, j + T ≤ B → lifeE segs e j T = lifeE (fun j' => if j' < B then segs j' else []) e j T
  | 0, _, _ => rfl
  | T + 1, j, h => by
    simp only [lifeE, if_pos (show j < B by omega), lifeE_trunc segs e B T (j + 1) (by omega)]
structure SchedX {Lab : Type} (evs : List (Ev Lab)) (X T : ℕ) : Prop where
  filt : evs.filter (Ev.isX X) = Ev.bld X :: (List.replicate T (Ev.lk X) ++ [Ev.ext X])
  adj : Adj X evs
  dec : ∃ A₀ C D, evs = A₀ ++ Ev.mrg X :: Ev.bld X :: (C ++ Ev.ext X :: D) ∧ (∀ e ∈ A₀, Ev.low X e) ∧
    ∀ i, Ev.ext i ∈ C → X < i
structure WorldX (P : WPar w K m₁ m₂) (X : ℕ) (τ : ℕ) (ε : ℝ) where
  m : ℕ
  s : Fin m → ℕ
  A : P.R → (ℕ → ℕ → Elem w) → Fin (P.n X) → Elem w
  law : ∀ r out, ((PMF.uniformOfFintype ((t : Fin m) → Equiv.Perm (Fin (P.n (s t))))).bind fun τ =>
      (P.mν X).map fun u => P.mG X r (actTO P s (List.finRange m) τ out) u) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n X)))).map
      fun (π : Equiv.Perm (Fin (P.n X))) => A r out ∘ ⇑π
  loc : ∀ j, j < X → ∀ t (σ : Equiv.Perm (Fin (P.n (s t)))) r out u,
    P.mG j r (actO P.n (s t) σ out) u = P.mG j r out u
  tag : ∀ O O' : Oracle w, (∀ x, (x 2 : ℕ) ≠ τ → O x = O' x) → ∀ i, i ≠ X →
    (P.M i).run O = (P.M i).run O' ∧ Tape.detRun (P.M i) O = Tape.detRun (P.M i) O'
  hyb : HybOK (P.n X) (P.M X) (P.fu X) (P.Sim X) (P.κ X) τ ε
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem step_of (P : WPar w K m₁ m₂) (k : ℕ) {τ : ℕ} {ε : ℝ} (evs : List (Ev P.Lab))
    (hS : SchedX evs (k + 1) (P.Tl (k + 1))) (hW : WorldX P (k + 1) τ ε)
    (ω₀ : P.St) (h0 : ω₀.out = fun _ => zArr) {β : Type} (F : P.R → β) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P k O evs ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P (k + 1) O evs ω₀ F) ε := by
  obtain ⟨pre, segs, post, hevs, hpo, hso, hpp⟩ := decomp (k + 1) evs (P.Tl (k + 1)) hS.filt hS.adj
  obtain ⟨A₀, C, D, hAB, hlow, hC⟩ := hS.dec
  have e1 : pre ++ Ev.bld (k + 1) :: (lifeE segs (Ev.lk (k + 1)) 0 (P.Tl (k + 1)) ++
      Ev.ext (k + 1) :: post) = (A₀ ++ [Ev.mrg (k + 1)]) ++ Ev.bld (k + 1) :: (C ++ Ev.ext (k + 1) :: D) := by
    have := hevs.symm.trans hAB
    simpa using this
  obtain ⟨hpre_eq, hrest⟩ := split_uniq _ _ _ _ _ e1 (fun h => by have := hpo _ h; simp [Ev.off] at this)
    (fun h => by
      rcases List.mem_append.1 h with h | h
      · have := hlow _ h; simp [Ev.low] at this
      · simp at h)
  have hmid : lifeE segs (Ev.lk (k + 1)) 0 (P.Tl (k + 1)) = C := by
    refine (split_uniq _ _ _ _ _ hrest ?_ (fun h => by have := hC _ h; omega)).1
    intro h
    rcases mem_lifeE_inv segs _ _ _ _ h with h | ⟨j, h⟩
    · simp at h
    · have := hso j _ h; simp [Ev.off] at this
  set T := P.Tl (k + 1)
  set segs' : ℕ → List (Ev P.Lab) := fun j' => if j' < 0 + T then segs j' else [] with hsegs'
  have hlt : lifeE segs (Ev.lk (k + 1)) 0 T = lifeE segs' (Ev.lk (k + 1)) 0 T :=
    lifeE_trunc segs _ (0 + T) T 0 le_rfl
  have hs : ∀ j, ∀ e ∈ segs' j, e.off (k + 1) ∧ e.tok k := by
    intro j e he
    simp only [hsegs'] at he
    split_ifs at he with hj
    · refine ⟨hso j e he, ?_⟩
      cases e with
      | ext i =>
        have hmem : Ev.ext i ∈ lifeE segs (Ev.lk (k + 1)) 0 T :=
          mem_lifeE segs _ _ T 0 j (Nat.zero_le _) hj he
        have h1 := hC i (hmid ▸ hmem)
        show k < i; omega
      | _ => trivial
    · simp at he
  rw [hevs, hlt, hpre_eq]
  rw [hpre_eq] at hpo
  have hpo' : ∀ e ∈ A₀ ++ [Ev.mrg (k + 1)], e.off (k + 1) := hpo
  refine world_step P k hW.hyb (A₀ ++ [Ev.mrg (k + 1)]) post segs' hpo' hpp hs ω₀ F
    (fun O => preL P k (k + 1) O A₀ ω₀ hW.A) (fun _ p => Ipre P (k + 1) p)
    (fun O => hpre_of P k (k + 1) O A₀ ω₀ h0 hW.s ?_ hW.A hW.law)
    (fun O => hDK_of P k (k + 1) O A₀ ω₀ hW.A) ?_
  · intro e he t
    have hl := hlow e he
    cases e with
    | mrg j => intro σ r out u; exact hW.loc j hl t σ r out u
    | ext j => intro _; have : j < k + 1 := hl; omega
    | _ => trivial
  · intro O O' hO
    refine ⟨?_, rfl, fun i hi => hW.tag O O' hO i hi⟩
    simp only [preL, pre_congr P k O O' A₀ hlow]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem chain_of (P : WPar w K m₁ m₂) (evs : List (Ev P.Lab)) (n : ℕ) (τ : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 ≤ ε k) (hS : ∀ k < n, SchedX evs (k + 1) (P.Tl (k + 1)))
    (hW : ∀ k < n, WorldX P (k + 1) (τ (k + 1)) (ε (k + 1)))
    (ω₀ : P.St) (h0 : ω₀.out = fun _ => zArr) {β : Type} (F : P.R → β) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P 0 O evs ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P n O evs ω₀ F)
      (∑ k ∈ Finset.range n, ε (k + 1)) :=
  chain (fun k => (PMF.uniformOfFintype (Oracle w)).bind fun O => world P k O evs ω₀ F) ε hε n
    fun k hk => step_of P k evs (hS k hk) (hW k hk) ω₀ h0 F
end Headline.WChain
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHoist Headline.WChain Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
theorem alive_iff (b r : ℕ) :
    aliveB K b r = true ↔ fullR K r (tgt K b) = true ∧ bt K r (tgt K b) = b := by
  simp [aliveB]
theorem alive_self {b : ℕ} (hb : 1 ≤ b) : aliveB K b b = true := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
  rw [alive_iff]
  exact ⟨by simp [fullR], bt_tgt K hb⟩
theorem alive_le {b r : ℕ} (h : aliveB K b r = true) : 1 ≤ b ∧ b ≤ r := by
  rw [alive_iff] at h
  obtain ⟨h1, -, h3⟩ := fullR_bt K r _ h.1
  rw [h.2] at h1 h3; exact ⟨h1, h3⟩
theorem fullR_succ_ne {r i : ℕ} (h : tgt K (r + 1) ≠ i) :
    fullR K (r + 1) i = (fullR K r i && decide (tgt K (r + 1) < i)) := by
  simp only [fullR]
  have : decide (i = tgt K (r + 1)) = false := by simp; omega
  rw [this, Bool.or_false]
theorem alive_succ {b r : ℕ} (h : aliveB K b (r + 1) = true) : r + 1 = b ∨ aliveB K b r = true := by
  rw [alive_iff] at h ⊢
  by_cases ht : tgt K (r + 1) = tgt K b
  · left
    have h2 := h.2
    rw [← ht, bt_tgt K (by omega)] at h2
    exact h2
  · right
    rw [bt_succ K r _ ht] at h
    refine ⟨?_, h.2⟩
    have := h.1
    rw [fullR_succ_ne K ht] at this
    simp only [Bool.and_eq_true] at this
    exact this.1
theorem alive_mono {b : ℕ} : ∀ r, aliveB K b r = true → ∀ r', b ≤ r' → r' ≤ r → aliveB K b r' = true
  | 0, h, r', _, _ => by have := alive_le K h; omega
  | r + 1, h, r', h1, h2 => by
    by_cases hr : r' = r + 1
    · subst hr; exact h
    · rcases alive_succ K h with e | e
      · omega
      · exact alive_mono r e r' h1 (by omega)
theorem alive_lvl {b X r : ℕ} (hb : aliveB K b r = true) (hX : aliveB K X r = true) (hbX : b < X) :
    tgt K X < tgt K b := by
  have hXr := alive_le K hX
  have hbX' := alive_mono K r hb X (by omega) hXr.2
  obtain ⟨q, rfl⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
  rw [alive_iff] at hbX'
  by_cases ht : tgt K (q + 1) = tgt K b
  · have h2 := hbX'.2
    rw [← ht, bt_tgt K (by omega)] at h2
    omega
  · have := hbX'.1
    rw [fullR_succ_ne K ht] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
theorem alive_rm {b X r : ℕ} (hb : aliveB K b r = true) (hb' : aliveB K b (r + 1) = false)
    (hX : aliveB K X r = true) (hX' : aliveB K X (r + 1) = true) (hbX : b < X) : False := by
  have hl := alive_lvl K hb hX hbX
  have h1 : tgt K b ≤ tgt K (r + 1) := by
    by_contra hc
    have hne : tgt K (r + 1) ≠ tgt K b := by omega
    rw [alive_iff] at hb
    have : aliveB K b (r + 1) = true := by
      rw [alive_iff, bt_succ K r _ hne, fullR_succ_ne K hne]
      simp only [hb.1, hb.2, Bool.true_and, decide_eq_true_eq, and_true]
      omega
    rw [this] at hb'; exact absurd hb' (by simp)
  rw [alive_iff, fullR_succ_ne K (by omega)] at hX'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hX'
  omega
end alive
section filt
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem envs_filter (X : ℕ) (l : List Lab) : (envs l).filter (Ev.isX X) = [] := by
  simp [envs, List.filter_map, Function.comp_def, Ev.isX]
theorem flatMap_single {β : Type} (t : ℕ) (L : List β) :
    ∀ n, (List.range n).flatMap (fun i => if i = t then L else []) = if t < n then L else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_single t L n]
    by_cases h : t < n
    · simp [h, show t < n + 1 by omega, show n ≠ t by omega]
    · by_cases h' : t = n
      · subst h'; simp
      · simp [h, show ¬ t < n + 1 by omega, show n ≠ t by omega]
theorem filt_lks (hK : 0 < K) (X c : ℕ) :
    (lks P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
  unfold lks
  rw [List.filter_flatMap]
  rw [List.flatMap_congr (g := fun i => if i = tgt K X then
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) else []) ?_]
  · rw [flatMap_single, if_pos (tgt_lt hK X)]
  · intro i _
    simp only [lvl, List.filter_append, envs_filter, List.nil_append]
    by_cases hf : fullR K (c / P0) i = true
    · rw [if_pos hf]
      by_cases hb : bt K (c / P0) i = X
      · have ht : tgt K X = i := by rw [← hb]; exact (fullR_bt K _ i hf).2.1
        have ha : aliveB K X (c / P0) = true := by rw [alive_iff, ht]; exact ⟨hf, hb⟩
        rw [if_pos ht.symm, if_pos ha, hb]
        simp [Ev.isX, extIf]
      · rw [List.filter_cons]
        have h1 : (Ev.lk (bt K (c / P0) i) : Ev Lab).isX X = false := by simp [Ev.isX, hb]
        have h2 : (extIf P0 K T c (bt K (c / P0) i) : List (Ev Lab)).filter (Ev.isX X) = [] := by
          unfold extIf; split_ifs <;> simp [Ev.isX, hb]
        rw [if_neg (by simp [h1]), h2]
        split_ifs with hi ha
        · subst hi; exact absurd ((alive_iff K X _).1 ha).2 hb
        · rfl
        · rfl
    · rw [if_neg hf]
      split_ifs with hi ha
      · subst hi; exact absurd ((alive_iff K X _).1 ha).1 hf
      · rfl
      · rfl
theorem filt_rbd (X c : ℕ) :
    (rbd P0 G T c).filter (Ev.isX X) =
      if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else [] := by
  unfold rbd
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd]
    by_cases hq : (c + 1) / P0 = X
    · rw [if_pos (show due P0 (c + 1) = true ∧ (c + 1) / P0 = X from ⟨hd, hq⟩)]
      subst hq
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX]
    · rw [if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hq h.2)]
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX, hq]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX, hq]
  · rw [if_neg hd, if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hd h.1)]; rfl
theorem filt_acc (hK : 0 < K) (X c : ℕ) :
    (acc P0 K G T c).filter (Ev.isX X) =
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) ++
      (if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else []) := by
  simp only [acc, List.filter_append, envs_filter, filt_lks G T hK, filt_rbd G T, List.nil_append,
    List.append_nil]
theorem cnt_props (Q : ℕ → Bool) (a : ℕ) (hd : ∀ c c', a ≤ c' → c' ≤ c → Q c = true → Q c' = true) :
    ∀ n, ((List.range' a n).filter Q).length ≤ n ∧
      (∀ c, a ≤ c → c < a + ((List.range' a n).filter Q).length → Q c = true) ∧
      (((List.range' a n).filter Q).length < n → Q (a + ((List.range' a n).filter Q).length) = false)
  | 0 => ⟨by simp, fun c h1 h2 => by simp at h2; omega, fun h => by simp at h⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := cnt_props Q a hd n
    rw [List.range'_1_concat, List.filter_append]
    set m := ((List.range' a n).filter Q).length with hm
    by_cases hq : Q (a + n) = true
    · have hmn : m = n := by
        by_contra hne
        have := h3 (by omega)
        rw [hd (a + n) (a + m) (by omega) (by omega) hq] at this; exact absurd this (by simp)
      simp only [List.filter_cons, hq, if_true, List.filter_nil, List.length_append, List.length_cons,
        List.length_nil]
      refine ⟨by omega, fun c hc1 hc2 => ?_, fun h => by omega⟩
      by_cases hc : c < a + m
      · exact h2 c hc1 hc
      · rw [show c = a + n by omega]; exact hq
    · have hq' : Q (a + n) = false := by simpa using hq
      simp only [List.filter_cons, hq', List.filter_nil, Bool.false_eq_true, if_false, List.append_nil]
      refine ⟨by omega, h2, fun h => ?_⟩
      by_cases hmn : m < n
      · exact h3 hmn
      · rw [show a + m = a + n by omega]; exact hq'
theorem flatMap_const_lk {α β : Type} (l : List α) (f : α → List β) (x : β) (h : ∀ a ∈ l, f a = [x]) :
    l.flatMap f = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
    simp [List.replicate_succ]
theorem flatMap_nil' {α β : Type} (l : List α) (f : α → List β) (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  rw [List.flatMap_congr h]; simp
theorem life_props (hP : 0 < P0) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 < T) :
    let Q : ℕ → Bool := fun c => aliveB K X (c / P0)
    let cnt := TlS P0 K T X
    1 ≤ cnt ∧ X * P0 + cnt ≤ T ∧ (∀ c, X * P0 ≤ c → c < X * P0 + cnt → Q c = true) ∧
      (∀ c, X * P0 + cnt ≤ c → c < T → Q c = false) := by
  intro Q cnt
  have hd : ∀ c c', X * P0 ≤ c' → c' ≤ c → Q c = true → Q c' = true := by
    intro c c' h1 h2 hq
    refine alive_mono K (c / P0) hq (c' / P0) ?_ (Nat.div_le_div_right h2)
    exact (Nat.le_div_iff_mul_le hP).2 h1
  have hQa : Q (X * P0) = true := by
    show aliveB K X (X * P0 / P0) = true
    rw [Nat.mul_div_cancel _ hP]; exact alive_self K hX
  obtain ⟨h1, h2, h3⟩ := cnt_props Q (X * P0) hd (T - X * P0)
  have hc : cnt = ((List.range' (X * P0) (T - X * P0)).filter Q).length := rfl
  rw [← hc] at h1 h2 h3
  have hpos : 1 ≤ cnt := by
    by_contra h0
    have := h3 (by omega)
    rw [show X * P0 + cnt = X * P0 by omega, hQa] at this; exact absurd this (by simp)
  refine ⟨hpos, by omega, h2, fun c hc1 hc2 => ?_⟩
  have hlt : cnt < T - X * P0 := by omega
  have hf := h3 hlt
  by_contra hq
  have := hd c (X * P0 + cnt) (by omega) hc1 (by simpa using hq)
  rw [hf] at this; exact absurd this (by simp)
theorem range_split (a T : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) :
    List.range T = List.range' 0 (a - 1) ++ (a - 1) :: List.range' a (T - a) := by
  rw [List.range_eq_range']
  have := (List.range'_append_1 : List.range' 0 (a - 1) ++ List.range' (0 + (a - 1)) (T - a + 1) =
    List.range' 0 (a - 1 + (T - a + 1)))
  rw [show a - 1 + (T - a + 1) = T by omega, show 0 + (a - 1) = a - 1 by omega, List.range'_succ,
    show a - 1 + 1 = a by omega] at this
  exact this.symm
theorem range'_split (a n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    List.range' a n = List.range' a (m - 1) ++ (a + m - 1) :: List.range' (a + m) (n - m) := by
  have := (List.range'_append_1 : List.range' a (m - 1) ++ List.range' (a + (m - 1)) (n - m + 1) =
    List.range' a (m - 1 + (n - m + 1)))
  rw [show m - 1 + (n - m + 1) = n by omega, List.range'_succ, show a + (m - 1) + 1 = a + m by omega,
    show a + (m - 1) = a + m - 1 by omega] at this
  exact this.symm
theorem due_X (hP : 0 < P0) {X : ℕ} (hX : 1 ≤ X) : due P0 (X * P0 - 1 + 1) = true := by
  have : 0 < X * P0 := Nat.mul_pos (by omega) hP
  simp only [due, decide_eq_true_eq, show X * P0 - 1 + 1 = X * P0 by omega]
  exact ⟨this, Nat.mul_mod_left _ _⟩
theorem rbd_none (_hP : 0 < P0) {X c : ℕ} (hc : c + 1 ≠ X * P0) :
    ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) := by
  rintro ⟨hd, hq⟩
  simp only [due, decide_eq_true_eq] at hd
  apply hc
  rw [← hq]
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)).symm
theorem filt_sched (hP : 0 < P0) (hK : 0 < K) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 ≤ T) :
    (schedE P0 K G T).filter (Ev.isX X) =
      Ev.bld X :: (List.replicate (TlS P0 K T X) (Ev.lk X) ++ [Ev.ext X]) := by
  have ha : 1 ≤ X * P0 := Nat.mul_pos (by omega) hP
  unfold schedE
  rw [List.filter_flatMap, range_split (X * P0) T ha hT, List.flatMap_append, List.flatMap_cons]
  have hpre : (List.range' 0 (X * P0 - 1)).flatMap (fun c => (acc P0 K G T c).filter (Ev.isX X)) = [] := by
    apply flatMap_nil'
    intro c hc
    rw [List.mem_range'_1] at hc
    rw [filt_acc G T hK, if_neg, if_neg (rbd_none hP (by omega))]
    · rfl
    · intro h
      have := (alive_le K h).2
      have : c / P0 < X := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      omega
  have hmid : (acc P0 K G T (X * P0 - 1)).filter (Ev.isX X) =
      Ev.bld X :: (if X * P0 = T then [Ev.ext X] else []) := by
    have hd' : (X * P0 - 1 + 1) / P0 = X := by
      rw [show X * P0 - 1 + 1 = X * P0 by omega, Nat.mul_div_cancel _ hP]
    have hna : ¬ aliveB K X ((X * P0 - 1) / P0) = true := by
      intro h
      have := (alive_le K h).2
      have : (X * P0 - 1) / P0 < X := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      omega
    rw [filt_acc G T hK, if_neg hna, if_pos ⟨due_X hP hX, hd'⟩]
    simp [show X * P0 - 1 + 1 = X * P0 by omega]
  have hpost : ∀ c ∈ List.range' (X * P0) (T - X * P0), (acc P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
    intro c hc
    rw [List.mem_range'_1] at hc
    rw [filt_acc G T hK, if_neg (rbd_none hP (by omega)), List.append_nil]
  rw [hpre, hmid, List.flatMap_congr hpost, List.nil_append]
  by_cases haT : X * P0 = T
  · rw [if_pos haT]
    have h0 : T - X * P0 = 0 := by omega
    simp [h0, TlS]
  · rw [if_neg haT]
    have hlt : X * P0 < T := by omega
    obtain ⟨c1, c2, c3, c4⟩ := life_props (K := K) (T := T) hP hX hlt
    set cnt := TlS P0 K T X
    rw [range'_split (X * P0) (T - X * P0) cnt c1 (by omega), List.flatMap_append, List.flatMap_cons]
    have e1 : (List.range' (X * P0) (cnt - 1)).flatMap (fun c =>
        if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) =
        List.replicate (cnt - 1) (Ev.lk X : Ev Lab) := by
      rw [flatMap_const_lk _ _ (Ev.lk X), List.length_range']
      intro c hc
      rw [List.mem_range'_1] at hc
      rw [if_pos (c3 c (by omega) (by omega)), extIf, if_neg]
      push Not
      exact ⟨by omega, by simpa using c3 (c + 1) (by omega) (by omega)⟩
    have e2 : (if aliveB K X ((X * P0 + cnt - 1) / P0) = true then
        Ev.lk X :: extIf P0 K T (X * P0 + cnt - 1) X else []) = [(Ev.lk X : Ev Lab), Ev.ext X] := by
      rw [if_pos (c3 _ (by omega) (by omega)), extIf, if_pos]
      rw [show X * P0 + cnt - 1 + 1 = X * P0 + cnt by omega]
      by_cases h : X * P0 + cnt = T
      · exact Or.inl h
      · exact Or.inr (c4 _ le_rfl (by omega))
    have e3 : (List.range' (X * P0 + cnt) (T - X * P0 - cnt)).flatMap (fun c =>
        if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) = ([] : List (Ev Lab)) := by
      apply flatMap_nil'
      intro c hc
      rw [List.mem_range'_1] at hc
      rw [if_neg (by simp [c4 c (by omega) (by omega)])]
    rw [e1, e2, e3]
    simp only [List.append_nil]
    rw [show cnt = cnt - 1 + 1 by omega, List.replicate_succ']
    simp
end filt
section adj
variable {Lab : Type} (X : ℕ)
def NS (l : List (Ev Lab)) : Prop := ∀ b, l ≠ Ev.ext X :: b
def AdjN (l : List (Ev Lab)) : Prop := Adj X l ∧ NS X l
theorem adjN_noext (l : List (Ev Lab)) (h : Ev.ext X ∉ l) : AdjN X l := by
  refine ⟨fun a b hl => absurd (by rw [hl]; simp) h, fun b hl => h (by rw [hl]; simp)⟩
theorem adjN_append {l₁ l₂ : List (Ev Lab)} (h₁ : AdjN X l₁) (h₂ : AdjN X l₂) : AdjN X (l₁ ++ l₂) := by
  refine ⟨fun a b h => ?_, fun b h => ?_⟩
  · rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · obtain ⟨hne, hl⟩ := h₂.1 a' b h2
      subst h1
      exact ⟨by simp [hne], by rwa [List.getLast_append_of_ne_nil _ hne]⟩
    · cases c' with
      | nil => exact absurd h2.symm (h₂.2 b)
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact h₁.1 a c'' h1
  · cases l₁ with
    | nil => exact h₂.2 b h
    | cons x l₁' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact h₁.2 l₁' (by rw [h.1])
theorem adjN_flatMap {α : Type} (f : α → List (Ev Lab)) :
    ∀ L : List α, (∀ x ∈ L, AdjN X (f x)) → AdjN X (L.flatMap f)
  | [], _ => adjN_noext X [] (by simp)
  | x :: L, h => by
    rw [List.flatMap_cons]
    exact adjN_append X (h x (List.mem_cons_self ..))
      (adjN_flatMap f L fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem adjN_two (y z : Ev Lab) (hy : ∀ i, y ≠ Ev.ext i) (hyz : z = Ev.ext X → y.isX X = true) :
    AdjN X [y, z] := by
  refine ⟨fun a b h => ?_, fun b h => ?_⟩
  · match a, h with
    | [], h =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (hy X)
    | [a0], h =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, h2, -⟩ := h
      exact ⟨by simp, by simpa using hyz h2⟩
    | a0 :: a1 :: a', h => simp at h
  · simp only [List.cons.injEq] at h
    exact hy X h.1
theorem adjN_if (y : Ev Lab) (b : ℕ) (p : Prop) [Decidable p] (hy : ∀ i, y ≠ Ev.ext i)
    (hyb : y.isX b = true) : AdjN X (y :: if p then [Ev.ext b] else []) := by
  split_ifs
  · refine adjN_two X y _ hy fun h => ?_
    simp only [Ev.ext.injEq] at h
    subst h; exact hyb
  · exact adjN_noext X [y] (by simpa using (hy X).symm)
theorem adjN_envs (l : List Lab) : AdjN X (envs l) := adjN_noext X _ (by simp [envs])
variable (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
theorem adjN_lvl (c i : ℕ) : AdjN X (lvl P0 K G T c i) := by
  unfold lvl
  refine adjN_append X (adjN_envs X _) ?_
  split_ifs
  · unfold extIf
    exact adjN_if X _ _ _ (fun i => by simp) (by simp [Ev.isX])
  · exact adjN_noext X [] (by simp)
theorem adjN_rbd (c : ℕ) : AdjN X (rbd P0 G T c) := by
  unfold rbd
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd]
    rw [show ∀ (a : List (Ev Lab)) (m b : Ev Lab) (L d : List (Ev Lab)),
        a ++ m :: b :: (L ++ d) = a ++ ([m] ++ ((b :: L) ++ d)) from fun _ _ _ _ _ => by simp]
    refine adjN_append X (adjN_envs X _) (adjN_append X (adjN_noext X _ (by simp)) ?_)
    exact adjN_append X (adjN_if X (Ev.bld ((c + 1) / P0)) _ _ (fun i => by simp) (by simp [Ev.isX]))
      (adjN_envs X _)
  · rw [if_neg hd]; exact adjN_noext X [] (by simp)
theorem adjN_acc (c : ℕ) : AdjN X (acc P0 K G T c) := by
  unfold acc lks
  exact adjN_append X (adjN_append X (adjN_append X (adjN_envs X _)
    (adjN_flatMap X _ _ fun i _ => adjN_lvl X P0 K G T c i)) (adjN_envs X _)) (adjN_rbd X P0 G T c)
theorem adj_sched : Adj X (schedE P0 K G T) :=
  (adjN_flatMap X _ _ fun c _ => adjN_acc X P0 K G T c).1
end adj
section dec
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem low_mono {X Y : ℕ} (e : Ev Lab) (h : Ev.low X e) (hXY : X ≤ Y) : Ev.low Y e := by
  cases e <;> simp only [Ev.low] at h ⊢ <;> omega
theorem mem_lvl {e : Ev Lab} {c i : ℕ} (h : e ∈ lvl P0 K G T c i) :
    (∃ l, e = Ev.env l) ∨ (fullR K (c / P0) i = true ∧ (e = Ev.lk (bt K (c / P0) i) ∨
      (e = Ev.ext (bt K (c / P0) i) ∧
        (c + 1 = T ∨ aliveB K (bt K (c / P0) i) ((c + 1) / P0) = false)))) := by
  unfold lvl at h
  rcases List.mem_append.1 h with h | h
  · left; simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; exact ⟨l, rfl⟩
  · right
    split_ifs at h with hf
    · refine ⟨hf, ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · unfold extIf at h
        split_ifs at h with hc
        · simp only [List.mem_singleton] at h; exact Or.inr ⟨h, hc⟩
        · simp at h
    · simp at h
theorem mem_rbd {e : Ev Lab} {c : ℕ} (h : e ∈ rbd P0 G T c) :
    (∃ l, e = Ev.env l) ∨ (e = Ev.mrg ((c + 1) / P0) ∨ e = Ev.bld ((c + 1) / P0) ∨
      (e = Ev.ext ((c + 1) / P0) ∧ c + 1 = T)) := by
  unfold rbd at h
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd] at h
    by_cases hT : c + 1 = T
    · rw [if_pos hT] at h
      simp only [envs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at h
      aesop
    · rw [if_neg hT] at h
      simp only [envs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at h
      aesop
  · rw [if_neg hd] at h; simp at h
theorem lks_low {e : Ev Lab} {c : ℕ} (h : e ∈ lks P0 K G T c) : Ev.low (c / P0 + 1) e := by
  unfold lks at h
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  have hb := fun hf => (fullR_bt K (c / P0) i hf).2.2
  rcases mem_lvl G T hi with ⟨l, rfl⟩ | ⟨hf, rfl | ⟨rfl, -⟩⟩
  · trivial
  · show _ < _; have := hb hf; omega
  · show _ < _; have := hb hf; omega
theorem acc_low {e : Ev Lab} {c : ℕ} (_hP : 0 < P0) (h : e ∈ acc P0 K G T c) :
    Ev.low ((c + 1) / P0 + 1) e := by
  have hm : c / P0 ≤ (c + 1) / P0 := Nat.div_le_div_right (Nat.le_succ c)
  unfold acc at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; trivial
  · exact low_mono e (lks_low G T h) (by omega)
  · simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; trivial
  · rcases mem_rbd G T h with ⟨l, rfl⟩ | rfl | rfl | ⟨rfl, -⟩ <;> simp [Ev.low]
theorem ext_mid (hP : 0 < P0) {X c i : ℕ} (hQ : aliveB K X (c / P0) = true)
    (hQ' : aliveB K X ((c + 1) / P0) = true) (hcT : c + 1 ≠ T) (h : Ev.ext i ∈ acc P0 K G T c) :
    X < i := by
  unfold acc at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp [envs] at h
  · unfold lks at h
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    rcases mem_lvl G T hj with ⟨l, hl⟩ | ⟨hf, hl | ⟨hl, hc⟩⟩
    · cases hl
    · cases hl
    · simp only [Ev.ext.injEq] at hl
      subst hl
      have hcl : aliveB K (bt K (c / P0) j) ((c + 1) / P0) = false := by
        rcases hc with hc | hc
        · exact absurd hc hcT
        · exact hc
      have hal : aliveB K (bt K (c / P0) j) (c / P0) = true := by
        rw [alive_iff, (fullR_bt K _ j hf).2.1]; exact ⟨hf, rfl⟩
      by_contra hlt
      rcases Nat.lt_or_ge (bt K (c / P0) j) X with hb | hb
      · by_cases hd : due P0 (c + 1) = true
        · have e1 : (c + 1) / P0 = c / P0 + 1 := by
            have := div_pred hP hd; rw [Nat.add_sub_cancel] at this; omega
          rw [e1] at hcl hQ'
          exact alive_rm K hal hcl hQ hQ' hb
        · have e1 : (c + 1) / P0 = c / P0 := div_acc hP (by simpa using hd)
          rw [e1, hal] at hcl; exact absurd hcl (by simp)
      · have hbX : bt K (c / P0) j = X := by omega
        rw [hbX, hQ'] at hcl; exact absurd hcl (by simp)
  · simp [envs] at h
  · rcases mem_rbd G T h with ⟨l, hl⟩ | hl | hl | ⟨-, hc⟩
    · cases hl
    · cases hl
    · cases hl
    · exact absurd hc hcT
theorem ext_lvl {X c j i : ℕ} (hQ : aliveB K X (c / P0) = true) (hj : j < tgt K X)
    (h : Ev.ext i ∈ lvl P0 K G T c j) : X < i := by
  rcases mem_lvl G T h with ⟨l, hl⟩ | ⟨hf, hl | ⟨hl, -⟩⟩
  · cases hl
  · cases hl
  · simp only [Ev.ext.injEq] at hl
    subst hl
    have ht := (fullR_bt K (c / P0) j hf).2.1
    have hal : aliveB K (bt K (c / P0) j) (c / P0) = true := by rw [alive_iff, ht]; exact ⟨hf, rfl⟩
    by_contra hlt
    rcases Nat.lt_or_ge (bt K (c / P0) j) X with hb | hb
    · have := alive_lvl K hal hQ hb; omega
    · have hbX : bt K (c / P0) j = X := by omega
      rw [hbX] at ht; omega
theorem lks_split (c t : ℕ) (ht : t < K) :
    lks P0 K G T c = (List.range t).flatMap (lvl P0 K G T c) ++ (lvl P0 K G T c t ++
      (List.range' (t + 1) (K - (t + 1))).flatMap (lvl P0 K G T c)) := by
  unfold lks
  rw [range_split (t + 1) K (by omega) ht, List.flatMap_append, List.flatMap_cons,
    show t + 1 - 1 = t by omega, ← List.range_eq_range']
theorem dec_sched (hP : 0 < P0) (hK : 0 < K) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 ≤ T) :
    ∃ A₀ C D, schedE P0 K G T = A₀ ++ Ev.mrg X :: Ev.bld X :: (C ++ Ev.ext X :: D) ∧
      (∀ e ∈ A₀, Ev.low X e) ∧ ∀ i, Ev.ext i ∈ C → X < i := by
  have ha : 1 ≤ X * P0 := Nat.mul_pos (by omega) hP
  set a := X * P0 with ha_def
  have hq : (a - 1 + 1) / P0 = X := by rw [show a - 1 + 1 = a by omega, ha_def, Nat.mul_div_cancel _ hP]
  have hr : (a - 1) / P0 + 1 = X := by
    have := div_pred hP (due_X hP hX); rw [Nat.add_sub_cancel] at this
    rw [show a - 1 + 1 = X * P0 by omega] at this; rw [this, Nat.mul_div_cancel _ hP]
  have hacc0 : acc P0 K G T (a - 1) = envs (G.ga (a - 1)) ++ lks P0 K G T (a - 1) ++ envs (G.gb (a - 1)) ++
      (envs (G.gc (a - 1)) ++ Ev.mrg X :: Ev.bld X ::
        ((if a = T then [Ev.ext X] else []) ++ envs (G.gd (a - 1)))) := by
    unfold acc rbd
    rw [if_pos (due_X hP hX), hq, show a - 1 + 1 = a by omega]
  set A₀ := (List.range' 0 (a - 1)).flatMap (acc P0 K G T) ++
    (envs (G.ga (a - 1)) ++ lks P0 K G T (a - 1) ++ envs (G.gb (a - 1)) ++ envs (G.gc (a - 1))) with hA₀
  have hlow : ∀ e ∈ A₀, Ev.low X e := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨c, hc, hce⟩ := List.mem_flatMap.1 h
      rw [List.mem_range'_1] at hc
      refine low_mono e (acc_low G T hP hce) ?_
      have : (c + 1) / P0 < X := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      omega
    · simp only [List.mem_append] at h
      rcases h with ((h | h) | h) | h
      · simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; trivial
      · exact low_mono e (lks_low G T h) (by omega)
      · simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; trivial
      · simp only [envs, List.mem_map] at h; obtain ⟨l, -, rfl⟩ := h; trivial
  have hsch : schedE P0 K G T = A₀ ++ Ev.mrg X :: Ev.bld X ::
      ((if a = T then [Ev.ext X] else []) ++ envs (G.gd (a - 1)) ++
        (List.range' a (T - a)).flatMap (acc P0 K G T)) := by
    unfold schedE
    rw [range_split a T ha hT, List.flatMap_append, List.flatMap_cons, hacc0, hA₀]
    simp only [List.append_assoc, List.cons_append]
  by_cases haT : a = T
  · refine ⟨A₀, [], envs (G.gd (a - 1)), ?_, hlow, by simp⟩
    rw [hsch, if_pos haT, show T - a = 0 by omega]
    simp
  · rw [if_neg haT] at hsch
    have hlt : a < T := by omega
    obtain ⟨c1, c2, c3, c4⟩ := life_props (K := K) (T := T) hP hX hlt
    set cnt := TlS P0 K T X
    set cX := a + cnt - 1
    set t := tgt K X
    have htK : t < K := tgt_lt hK X
    have hQX : aliveB K X (cX / P0) = true := c3 cX (by omega) (by omega)
    have hfX : fullR K (cX / P0) t = true := ((alive_iff K X _).1 hQX).1
    have hbX : bt K (cX / P0) t = X := ((alive_iff K X _).1 hQX).2
    have hext : (extIf P0 K T cX X : List (Ev Lab)) = [Ev.ext X] := by
      rw [extIf, if_pos]
      rw [show cX + 1 = a + cnt by omega]
      by_cases h : a + cnt = T
      · exact Or.inl h
      · exact Or.inr (c4 _ le_rfl (by omega))
    have hlvl : lvl P0 K G T cX t = envs (G.gl cX t) ++ [Ev.lk X, Ev.ext X] := by
      unfold lvl; rw [if_pos hfX, hbX, hext]
    set C := envs (G.gd (a - 1)) ++ (List.range' a (cnt - 1)).flatMap (acc P0 K G T) ++
      (envs (G.ga cX) ++ (List.range t).flatMap (lvl P0 K G T cX) ++ envs (G.gl cX t) ++ [Ev.lk X])
      with hC
    set D := (List.range' (t + 1) (K - (t + 1))).flatMap (lvl P0 K G T cX) ++ envs (G.gb cX) ++
      rbd P0 G T cX ++ (List.range' (a + cnt) (T - a - cnt)).flatMap (acc P0 K G T) with hD
    refine ⟨A₀, C, D, ?_, hlow, ?_⟩
    · rw [hsch, range'_split a (T - a) cnt c1 (by omega), List.flatMap_append, List.flatMap_cons]
      rw [show a + cnt - 1 = cX from rfl, show T - a - cnt = T - a - cnt from rfl]
      have haccX : acc P0 K G T cX = envs (G.ga cX) ++ ((List.range t).flatMap (lvl P0 K G T cX) ++
          ((envs (G.gl cX t) ++ [Ev.lk X, Ev.ext X]) ++
            (List.range' (t + 1) (K - (t + 1))).flatMap (lvl P0 K G T cX))) ++
          envs (G.gb cX) ++ rbd P0 G T cX := by
        unfold acc; rw [lks_split G T cX t htK, hlvl]
      rw [haccX, hC, hD]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro i hi
      rw [hC] at hi
      simp only [List.mem_append] at hi
      rcases hi with (h | h) | (((h | h) | h) | h)
      · simp [envs] at h
      · obtain ⟨c, hc, hce⟩ := List.mem_flatMap.1 h
        rw [List.mem_range'_1] at hc
        exact ext_mid G T hP (c3 c (by omega) (by omega)) (c3 (c + 1) (by omega) (by omega))
          (by omega) hce
      · simp [envs] at h
      · obtain ⟨j, hj, hje⟩ := List.mem_flatMap.1 h
        exact ext_lvl G T hQX (List.mem_range.1 hj) hje
      · simp [envs] at h
      · simp at h
theorem schedX (hP : 0 < P0) (hK : 0 < K) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 ≤ T) :
    SchedX (schedE P0 K G T) X (TlS P0 K T X) :=
  ⟨filt_sched G T hP hK hX hT, adj_sched X P0 K G T, dec_sched G T hP hK hX hT⟩
end dec
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem chain_sched {w KR m₁ m₂ : ℕ} (P : WPar w KR m₁ m₂) {P0 K : ℕ} (hP : 0 < P0) (hK : 0 < K)
    (G : Glue P.Lab) (T : ℕ) (hTl : ∀ X, 1 ≤ X → X * P0 ≤ T → P.Tl X = TlS P0 K T X)
    (τ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (hW : ∀ k < T / P0, WorldX P (k + 1) (τ (k + 1)) (ε (k + 1)))
    (ω₀ : P.St) (h0 : ω₀.out = fun _ => zArr) {β : Type} (F : P.R → β) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P 0 O (schedE P0 K G T) ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => world P (T / P0) O (schedE P0 K G T) ω₀ F)
      (∑ k ∈ Finset.range (T / P0), ε (k + 1)) := by
  refine chain_of P _ (T / P0) τ ε hε (fun k hk => ?_) hW ω₀ h0 F
  have hb : (k + 1) * P0 ≤ T := (Nat.le_div_iff_mul_le hP).1 (by omega)
  rw [hTl (k + 1) (by omega) hb]
  exact schedX G T hP hK (by omega) hb
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section circ0
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem cBs_law0 (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      ∀ (mem : Mem w) (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3),
        Exch.nR mkR (cat ns (fun i r => nrm (y i r))) ≤ nT →
        ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
          PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT)
            (wB ns bs mem (fun i => y i ∘ (Function.update σs 0 (1 : Perm (Fin (ns 0)))) i))) =
        (PMF.uniformOfFintype (Perm (Fin nT))).map (fun π : Perm (Fin nT) =>
          PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
            (Exch.cmpT mkR zR σc (cat ns (fun i r => nrm (y i r))) ∘ π)) := by
  obtain ⟨σ, hT, hrest⟩ := rest_law hM hC hR h
  refine ⟨σ, fun mem y hRn => ?_⟩
  have hw := h.hw
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, hlawM⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  set x₀ := cat ns (fun i r => nrm (y i r)) with hx₀
  set F : (Fin nT → Rec w 3) → Mem w := PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb with hF
  set R : (Fin (Sz ns) → Rec w 3) → PMF (Fin nT → Rec w 3) := fun x =>
    (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
      OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm x))) with hR'
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hstep : ∀ σs : (i : Fin (k + 1)) → Perm (Fin (ns i)),
      PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem (fun i => y i ∘ σs i)) =
        (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π =>
          (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 π))).map F := by
    intro σs
    unfold cBs
    rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
    have hrd : readRecs w 3 (ns 0) (bs 0) (wB ns bs mem (fun i => y i ∘ σs i)) = y 0 ∘ σs 0 := by
      funext r c; exact wB_in ns bs mem _ hD 0 r c
    rw [hrd]
    rw [show (fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0)
          (OptShuffle.output cO u (y 0 ∘ σs 0)))) =
        (fun v => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
          (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) v)) ∘
          (fun u => OptShuffle.output cO u (y 0 ∘ σs 0)) from rfl, ← PMF.bind_map, hlawO, PMF.bind_map]
    have key : ∀ π : Perm (Fin (ns 0)), PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) ((y 0 ∘ σs 0) ∘ π)) =
        (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)))).map F := by
      intro π
      rw [wB_upd h, upd_comp, hrest, clean_wB h, gath_wB h]
      rw [show (cat ns fun i r => nrm ((y i ∘ Function.update σs 0 (σs 0 * π) i) r)) =
        x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)) from
          cat_comp ns (fun i r => nrm (y i r)) _]
      rw [hR', PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun tm => ?_)
      rw [PMF.map_comp]; rfl
    exact (congrArg (PMF.bind _) (funext fun π => key π)).trans
      (mulL_avg (σs 0) (fun π => (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 π))).map F))
  simp_rw [hstep]
  simp only [Function.update_idem]
  rw [upd_avg (fun σs => (R (x₀ ∘ OptShuffle.multiBlockPerm ns σs)).map F)]
  have hnx : nrmA x₀ = x₀ := by funext j; simp only [nrmA, hx₀, cat]; exact nrm_nrm hw _
  have hd : ∀ i, mkR (x₀ i) = false → x₀ i = zR := by
    intro i hi; simp only [hx₀, cat] at hi ⊢; exact nrm_dummy hw _ hi
  have hM' : (PMF.uniformOfFintype (((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape)).map
      (fun ω => nrmA (OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1))) =
      (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x₀ ∘ π) := by
    have := congrArg (PMF.map nrmA) (hlawM x₀)
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [show (fun ω : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape =>
      nrmA (OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1))) =
      nrmA ∘ (fun ω => OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1)) from rfl, this]
    congr 1; funext π
    show nrmA (x₀ ∘ π) = x₀ ∘ π
    rw [nrmA_comp, hnx]
  have hu0 : ∀ i, mkR (Exch.cmpT (T := nT) mkR zR σ x₀ i) = false → Exch.cmpT (T := nT) mkR zR σ x₀ i = zR := by
    intro i hi
    unfold Exch.cmpT at hi ⊢
    split_ifs at hi ⊢ with h1
    · exact hd _ hi
    · rfl
  have hch := Shuf.chain mkR zR ns σ (fun tm x => nrmA (OptShuffle.output cM tm x))
    (fun tr u => OptShuffle.output cR tr u) x₀ hT (mkR_zR hw) hd hRn hM' (hlawR _ hu0)
  rw [show ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (R (x₀ ∘ OptShuffle.multiBlockPerm ns σs)).map F) =
    (((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
        OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm
          (x₀ ∘ OptShuffle.multiBlockPerm ns σs)))))).map F by rw [PMF.map_bind], hch, PMF.map_comp]
  rfl
end circ0
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.WMerge
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit OptCompactLib Equiv
open Headline.WOram Headline.WHoist
variable {w : ℕ}
def consP {m n0 : ℕ} {ns : Fin m → ℕ} (τ : (t : Fin m) → Perm (Fin (ns t))) :
    (i : Fin (m + 1)) → Perm (Fin (nsB n0 ns i)) :=
  Fin.cons (α := fun i => Perm (Fin (nsB n0 ns i))) (1 : Perm (Fin n0)) τ
theorem yB_comp {m n0 : ℕ} {ns : Fin m → ℕ} (d : Fin n0 → Elem w)
    (tabs : (t : Fin m) → Fin (ns t) → Elem w) (τ : (t : Fin m) → Perm (Fin (ns t))) :
    yB d (fun t => tabs t ∘ ⇑(τ t)) = fun i => yB d tabs i ∘ ⇑(consP (n0 := n0) τ i) := by
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · rfl
  · rfl
theorem avg_cons {m : ℕ} {ns : Fin (m + 1) → ℕ} {β : Type}
    (G : ((i : Fin (m + 1)) → Perm (Fin (ns i))) → PMF β) :
    ((PMF.uniformOfFintype ((i : Fin (m + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      G (Function.update σs 0 1)) =
    (PMF.uniformOfFintype ((t : Fin m) → Perm (Fin (ns t.succ)))).bind fun τ =>
      G (Fin.cons (α := fun i => Perm (Fin (ns i))) 1 τ) := by
  have hU : (PMF.uniformOfFintype (Perm (Fin (ns 0)) × ((t : Fin m) → Perm (Fin (ns t.succ))))).map
      (Fin.consEquiv (fun i => Perm (Fin (ns i)))) =
      PMF.uniformOfFintype ((i : Fin (m + 1)) → Perm (Fin (ns i))) := by
    have := PerfORAM.map_uniform_equiv (Fin.consEquiv (fun i => Perm (Fin (ns i)))) id
    rw [PMF.map_id] at this; exact this
  rw [← hU, PMF.bind_map, Shuf.bind_prod]
  simp only [Function.comp, Fin.consEquiv, Equiv.coe_fn_mk, Fin.update_cons_zero]
  exact PMF.bind_const _ _
theorem rdT_write (tb nT : ℕ) (mem : Mem w) (z : Fin nT → Rec w 3) :
    rdT tb nT (PerfORAM.writeRecs mem tb z) = fun j => decElem (z j) := by
  funext j; simp only [rdT, PerfORAM.readRecs_writeRecs]
theorem okR_comp {m n0 : ℕ} {ns : Fin m → ℕ} (nT : ℕ) (y : (i : Fin (m + 1)) → Fin (nsB n0 ns i) → Rec w 3)
    (σs : (i : Fin (m + 1)) → Perm (Fin (nsB n0 ns i))) :
    okR nT (fun i => y i ∘ ⇑(σs i)) ↔ okR nT y := by
  unfold okR
  have e : cat (nsB n0 ns) (fun i r => nrm ((y i ∘ ⇑(σs i)) r)) =
      cat (nsB n0 ns) (fun i r => nrm (y i r)) ∘ OptShuffle.multiBlockPerm (nsB n0 ns) σs :=
    cat_comp (nsB n0 ns) (fun i r => nrm (y i r)) σs
  rw [e]
  unfold Exch.nR
  rw [Exch.count_perm]
section merge
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
noncomputable def σc : (Fin (Sz (nsB n0 ns)) → Bool) → Perm (Fin (Sz (nsB n0 ns))) :=
  Classical.choose (cBs_law0 hA.orp hA.multi hA.cmp hA.rd L.hL)
open Classical in
noncomputable def Aof (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) : Fin nT → Elem w :=
    if okR nT (yB d tabs) then
      fun j => decElem (Exch.cmpT (T := nT) mkR zR (σc hA L) (cat (nsB n0 ns) (fun i r => nrm (yB d tabs i r))) j)
    else cst nT
theorem law (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    ((PMF.uniformOfFintype ((t : Fin m) → Perm (Fin (ns t)))).bind fun τ =>
      (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map fun u =>
        mOut hA L base d (fun t => tabs t ∘ ⇑(τ t)) u) =
    (PMF.uniformOfFintype (Perm (Fin nT))).map fun (π : Perm (Fin nT)) => Aof hA L d tabs ∘ ⇑π := by
  classical
  have hok : ∀ τ : (t : Fin m) → Perm (Fin (ns t)),
      okR nT (yB d (fun t => tabs t ∘ ⇑(τ t))) ↔ okR nT (yB d tabs) := fun τ => by
    rw [yB_comp]; exact okR_comp nT _ _
  by_cases h : okR nT (yB d tabs)
  · have hσ := Classical.choose_spec (cBs_law0 hA.orp hA.multi hA.cmp hA.rd L.hL) base (yB d tabs) h
    have e1 : ∀ τ : (t : Fin m) → Perm (Fin (ns t)),
        (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (fun u =>
          mOut hA L base d (fun t => tabs t ∘ ⇑(τ t)) u) =
        (PerfORAM.RunD (circ hA L) (wB (nsB n0 ns) L.bs base
          (fun i => yB d tabs i ∘ ⇑(consP (n0 := n0) τ i)))).map (rdT L.tb nT) := by
      intro τ
      unfold PerfORAM.RunD
      rw [PMF.map_comp]
      congr 1; funext u
      simp only [mOut, Function.comp, yB_comp]
      rw [if_pos ((okR_comp nT _ _).2 h)]
    simp_rw [e1]
    have e2 := avg_cons (ns := nsB n0 ns) (fun σs => (PerfORAM.RunD (circ hA L) (wB (nsB n0 ns) L.bs base
      (fun i => yB d tabs i ∘ ⇑(σs i)))).map (rdT L.tb nT))
    refine e2.symm.trans ?_
    simp_rw [← PMF.map_bind]
    unfold circ
    rw [hσ, PMF.map_comp]
    congr 1; funext π
    simp only [Function.comp, rdT_write, Aof, if_pos h]
    rfl
  · have e1 : ∀ τ : (t : Fin m) → Perm (Fin (ns t)),
        (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (fun u =>
          mOut hA L base d (fun t => tabs t ∘ ⇑(τ t)) u) = PMF.pure (cst nT) := by
      intro τ
      simp only [mOut, if_neg (fun h' => h ((hok τ).1 h'))]
      exact map_const' _ _
    simp_rw [e1]
    rw [PMF.bind_const]
    simp only [Aof, if_neg h]
    exact (map_const' _ _).symm
theorem lawT (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    ((PMF.uniformOfFintype ((t : Fin m) → Perm (Fin (ns t)))).bind fun τ =>
      (PMF.uniformOfFintype (MT hA L)).map fun u =>
        mOutT hA L base d (fun t => tabs t ∘ ⇑(τ t)) u) =
    (PMF.uniformOfFintype (Perm (Fin nT))).map fun (π : Perm (Fin nT)) => Aof hA L d tabs ∘ ⇑π := by
  rw [← law hA L base d tabs]
  congr 1; funext τ
  exact PerfORAM.map_uniform_equiv (MT.e hA L) (fun v => mOut hA L base d (fun t => tabs t ∘ ⇑(τ t)) v)
end merge
section tabs
variable {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂) {m : ℕ} (s : Fin m → ℕ)
theorem actTO_at (hs : Function.Injective s) (τ : (t : Fin m) → Perm (Fin (P.n (s t))))
    (out : ℕ → ℕ → Elem w) (t : Fin m) :
    ∀ ts : List (Fin m), ts.Nodup → actTO P s ts τ out (s t) =
      if t ∈ ts then permA (P.n (s t)) (τ t) (out (s t)) else out (s t)
  | [], _ => by simp [actTO]
  | t' :: ts, hnd => by
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.1 hnd
    have ih := actTO_at hs τ out t ts hnd'
    show actO P.n (s t') (τ t') (actTO P s ts τ out) (s t) = _
    by_cases ht : t' = t
    · subst ht
      simp only [actO, Function.update_self, ih, if_neg hn, List.mem_cons_self, if_true]
    · have hne : s t ≠ s t' := fun e => ht (hs e).symm
      simp only [actO, Function.update_of_ne hne, ih, List.mem_cons, Ne.symm ht, false_or]
theorem tabs_actTO (hs : Function.Injective s) (τ : (t : Fin m) → Perm (Fin (P.n (s t))))
    (out : ℕ → ℕ → Elem w) :
    tabsOf P.n s (actTO P s (List.finRange m) τ out) = fun t => tabsOf P.n s out t ∘ ⇑(τ t) := by
  funext t j
  simp only [tabsOf, actTO_at P s hs τ out t _ (List.nodup_finRange m), List.mem_finRange, if_true,
    Function.comp, permA, j.2, dif_pos]
theorem tabs_actO_off (i : ℕ) (hi : ∀ t, s t ≠ i) (σ : Perm (Fin (P.n i))) (out : ℕ → ℕ → Elem w) :
    tabsOf P.n s (actO P.n i σ out) = tabsOf P.n s out := by
  funext t j
  simp only [tabsOf, actO, Function.update_of_ne (hi t)]
end tabs
end Headline.WMerge
end
section
set_option autoImplicit false
namespace Headline.HCap
open Headline.HSched Headline.HInst
theorem two_adic (r : ℕ) : ∃ q, r + 1 = 2 ^ padicValNat 2 (r + 1) * (2 * q + 1) := by
  have hd : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (padicValNat 2 (r + 1) + 1) ∣ r + 1 := pow_succ_padicValNat_not_dvd (by omega)
  generalize padicValNat 2 (r + 1) = v at *
  obtain ⟨m, hm⟩ := hd
  have hodd : m % 2 = 1 := by
    by_contra hc
    apply hnd
    obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨k, by rw [hm, pow_succ]; ring⟩
  exact ⟨m / 2, by rw [hm]; congr 1; omega⟩
theorem bit_succ (r t q i : ℕ) (h : r + 1 = 2 ^ t * (2 * q + 1)) :
    ((r + 1) / 2 ^ i % 2 = 1 ↔ (i = t ∨ (t < i ∧ r / 2 ^ i % 2 = 1))) := by
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  rcases lt_trichotomy i t with hi | hi | hi
  ·
    have hdv : 2 ^ (i + 1) ∣ r + 1 := by
      rw [h]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := hdv
    have : (r + 1) / 2 ^ i = 2 * k := by
      rw [hk, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [this]; constructor
    · intro h'; omega
    · rintro (h' | ⟨h', _⟩) <;> omega
  · subst hi
    have : (r + 1) / 2 ^ i = 2 * q + 1 := by rw [h, Nat.mul_div_cancel_left _ hp]
    rw [this]; simp
  ·
    obtain ⟨d, rfl⟩ : ∃ d, i = t + 1 + d := ⟨i - t - 1, by omega⟩
    have e1 : r + 1 = 2 ^ (t + 1) * q + 2 ^ t := by rw [h, pow_succ]; ring
    have e2 : r = 2 ^ (t + 1) * q + (2 ^ t - 1) := by omega
    have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have d1 : (r + 1) / 2 ^ (t + 1) = q := by
      rw [e1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have d2 : r / 2 ^ (t + 1) = q := by
      rw [e2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e3 : ∀ x, x / 2 ^ (t + 1 + d) = x / 2 ^ (t + 1) / 2 ^ d := fun x => by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e3, e3, d1, d2]
    constructor
    · intro h'; exact Or.inr ⟨by omega, h'⟩
    · rintro (h' | ⟨_, h'⟩)
      · omega
      · exact h'
theorem fullR_iff (K : ℕ) : ∀ (r i : ℕ), i + 1 < K → (fullR K r i = true ↔ r / 2 ^ i % 2 = 1)
  | 0, i, _ => by simp [fullR]
  | r + 1, i, hi => by
    obtain ⟨q, hq⟩ := two_adic r
    have ih := fullR_iff K r i hi
    have hb := bit_succ r _ q i hq
    by_cases hK : padicValNat 2 (r + 1) ≤ K - 1
    · have htg : tgt K (r + 1) = padicValNat 2 (r + 1) := by unfold tgt; rw [min_eq_left hK]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨h2, h1⟩
    · have htg : tgt K (r + 1) = K - 1 := by unfold tgt; rw [min_eq_right (by omega)]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨_, h2⟩ | h1) <;> omega
      · rintro (h1 | ⟨h1, _⟩) <;> omega
theorem srcs_of_tgt (K r : ℕ) (hr : 0 < r) (ht : tgt K r + 1 < K) :
    (∀ i < tgt K r, fullR K (r - 1) i = true) ∧ fullR K (r - 1) (tgt K r) = false := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := two_adic r'
  have htv : tgt K (r' + 1) = padicValNat 2 (r' + 1) := by
    unfold tgt; rw [min_eq_left]; unfold tgt at ht
    by_contra hc; rw [min_eq_right (by omega)] at ht; omega
  rw [htv] at ht ⊢
  set t := padicValNat 2 (r' + 1)
  clear_value t
  have e2 : r' = 2 ^ (t + 1) * q + (2 ^ t - 1) := by
    have h1 : 2 ^ (t + 1) * q + 2 ^ t = r' + 1 := by rw [hq, pow_succ]; ring
    have hp := Nat.two_pow_pos t
    omega
  refine ⟨fun i hi => (fullR_iff K r' i (by omega)).2 ?_, ?_⟩
  ·
    have hlt : 2 ^ i < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hi
    obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - i - 1, by omega⟩
    have e : 2 ^ (i + 1 + d) - 1 = 2 ^ i * (2 * 2 ^ d - 1) + (2 ^ i - 1) := by
      have h1 : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by rw [pow_add, pow_add, pow_one]; ring
      have h2 : 1 ≤ 2 * 2 ^ d := by have := Nat.two_pow_pos d; omega
      have h3 := Nat.two_pow_pos i
      rw [h1, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ i ≤ 2 ^ i * (2 * 2 ^ d) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e3 : 2 ^ (i + 1 + d + 1) * q = 2 ^ i * (2 * 2 ^ (d + 1) * q) := by
      rw [show i + 1 + d + 1 = i + (d + 1 + 1) by ring, pow_add, pow_succ]; ring
    rw [e2, e, e3, ← Nat.add_assoc, ← Nat.mul_add, Nat.mul_add_div (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (by have := Nat.two_pow_pos i; omega), Nat.add_zero]
    have : 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 := by have := Nat.two_pow_pos d; omega
    rw [this, Nat.mul_assoc]
    generalize 2 ^ (d + 1) * q = A
    generalize 2 ^ d - 1 = B
    omega
  ·
    rcases hb : fullR K r' t with _ | _
    · rfl
    · exfalso
      have h1 := (fullR_iff K r' t (by omega)).1 hb
      have hlt : 2 ^ t - 1 < 2 ^ t := by have := Nat.two_pow_pos t; omega
      have e3 : 2 ^ (t + 1) * q = 2 ^ t * (2 * q) := by rw [pow_succ]; ring
      rw [e2, e3, Nat.mul_add_div (Nat.two_pow_pos t), Nat.div_eq_of_lt hlt, Nat.add_zero] at h1
      omega
end Headline.HCap
end
section
set_option autoImplicit false
namespace Headline.WNoOv
open Headline.HSched Headline.WSched
variable (K : ℕ)
theorem no_overwrite {r : ℕ} (ht : tgt K (r + 1) + 1 < K) : fullR K r (tgt K (r + 1)) = false := by
  have := (HCap.srcs_of_tgt K (r + 1) (by omega) ht).2
  simpa using this
theorem alive_xl (hK : 0 < K) {b r : ℕ} (hb : aliveB K b r = true) :
    aliveB K b (r + 1) = false ↔ xlR K (r + 1) (tgt K b) = true := by
  have hle := alive_le K hb
  rw [alive_iff] at hb
  obtain ⟨hf, hbt⟩ := hb
  have htl := tgt_lt hK (r + 1)
  simp only [xlR, hf, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (tgt K b) (tgt K (r + 1)) with hl | hl | hl
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, fullR_succ_ne K hne] at hA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
        omega
    simp only [this, true_iff]; exact Or.inl hl
  · have hA : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, hl, bt_tgt K (by omega)] at hA
        omega
    simp only [hA, true_iff]
    right
    refine ⟨hl, ?_⟩
    by_contra hc
    have := no_overwrite K (r := r) (by omega)
    rw [← hl, hf] at this
    exact absurd this (by simp)
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have hA : aliveB K b (r + 1) = true := by
      rw [alive_iff, bt_succ K r _ hne, fullR_succ_ne K hne, hf, hbt]
      simp only [Bool.true_and, decide_eq_true_eq, and_true]; exact hl
    simp only [hA, Bool.true_eq_false, false_iff, not_or, not_lt, not_and]
    exact ⟨by omega, fun h => by omega⟩
theorem xs_nodup (X : ℕ) : (xs K X).Nodup := (List.nodup_range).filter _
theorem xs_zero : xs K 0 = [] := by
  simp [xs, xlR]
theorem src_alive (hK : 0 < K) {X : ℕ} (t : Fin (xs K X).length) :
    aliveB K (src K X t) (X - 1) = true ∧ aliveB K (src K X t) X = false := by
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; have := t.2; simp [xs_zero] at this
    · exact h
  have ha : aliveB K (src K X t) (X - 1) = true := by
    rw [alive_iff, src_tgt]; exact ⟨src_full K t, rfl⟩
  refine ⟨ha, ?_⟩
  have := (alive_xl K hK ha).2
  rw [Nat.sub_add_cancel hX, src_tgt] at this
  exact this ((xs_mem K).1 (xs_get_mem K X t)).2
theorem src_inj (X : ℕ) : Function.Injective (src K X) := by
  intro t t' h
  have h1 := src_tgt K t; have h2 := src_tgt K t'
  rw [h, h2] at h1
  exact (List.Nodup.get_inj_iff (xs_nodup K X)).1 h1.symm
theorem src_disj (hK : 0 < K) {X Y : ℕ} (hXY : X ≠ Y) (t : Fin (xs K X).length) (t' : Fin (xs K Y).length) :
    src K X t ≠ src K Y t' := by
  intro h
  wlog hlt : X < Y generalizing X Y
  · exact this (Ne.symm hXY) t' t h.symm (by omega)
  obtain ⟨a1, d1⟩ := src_alive K hK t
  obtain ⟨a2, -⟩ := src_alive K hK t'
  rw [h] at a1 d1
  have hb := alive_le K a1
  have hY : 1 ≤ Y := by omega
  have := alive_mono K (Y - 1) a2 X (by omega) (by omega)
  rw [this] at d1; exact absurd d1 (by simp)
end Headline.WNoOv
end
section
set_option autoImplicit false
namespace Headline.HErr
open OblivRAM OblivRAMLib Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
open scoped ENNReal
theorem pow_ge : ∀ L : ℕ, 10 ≤ L → 64 * L ≤ 2 ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.lt_or_ge L 10 with h | h
    · obtain rfl : L = 9 := by omega
      norm_num
    · have := ih h; rw [pow_succ]; omega
section budget
variable {w N lam : ℕ} (h : Hard w N lam)
theorem level_le (T t : ℕ) : T / (2 ^ l0 lam * 2 ^ t) * nTv N lam t ^ 2 ≤ 2 * T * N := by
  set q := 2 ^ l0 lam * 2 ^ t with hq
  have h1 : nTv N lam t ^ 2 ≤ N * (2 * q) := by
    rw [sq]
    have a1 : nTv N lam t ≤ N := min_le_right _ _
    have a2 : nTv N lam t ≤ 2 * q := by
      have : 2 ^ (l0 lam + 1 + t) = 2 * q := by rw [hq, ← pow_add, ← pow_succ']; congr 1; omega
      rw [← this]; exact min_le_left _ _
    exact Nat.mul_le_mul a1 a2
  have h2 : T / q * q ≤ T := Nat.div_mul_le_self T q
  have h3 : T / q * nTv N lam t ^ 2 ≤ T / q * (N * (2 * q)) := Nat.mul_le_mul_left _ h1
  have h4 : T / q * (N * (2 * q)) = 2 * N * (T / q * q) := by ring
  have h5 : 2 * N * (T / q * q) ≤ 2 * N * T := Nat.mul_le_mul_left _ h2
  have h6 : 2 * N * T = 2 * T * N := by ring
  omega
include h in
theorem L32 : 32 * LL N ≤ N := by
  have h1 := L_ge h
  have h2 := HCost.two_L h
  have h3 := pow_ge (LL N) (by
    have : (10 : ℕ) ≤ 2 ^ 50 := by norm_num
    omega)
  omega
include h in
theorem eps_nat (T : ℕ) :
    16 * ∑ c ∈ (Finset.range (T + 1)).filter (fun c => due (2 ^ l0 lam) c = true),
      nTv N lam (tj (2 ^ l0 lam) (KK N lam) c) ^ 2 ≤ T * (N + 1) ^ 2 := by
  have hA := HAmort.amort (2 ^ l0 lam) (KK N lam) T (Nat.two_pow_pos _) (K_pos h)
    (fun t => nTv N lam t ^ 2)
  have hB : ∑ t ∈ Finset.range (KK N lam), T / (2 ^ l0 lam * 2 ^ t) * nTv N lam t ^ 2 ≤
      KK N lam * (2 * T * N) := by
    calc _ ≤ ∑ _t ∈ Finset.range (KK N lam), 2 * T * N := Finset.sum_le_sum fun t _ => level_le T t
      _ = KK N lam * (2 * T * N) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hK : KK N lam ≤ LL N := by unfold KK; omega
  have hL := L32 h
  have hC : 16 * (KK N lam * (2 * T * N)) ≤ T * (N + 1) ^ 2 := by
    have e1 : 16 * (KK N lam * (2 * T * N)) = T * (N * (32 * KK N lam)) := by ring
    rw [e1]
    refine Nat.mul_le_mul_left _ ?_
    calc N * (32 * KK N lam) ≤ N * N := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (N + 1) ^ 2 := by nlinarith
  calc 16 * _ ≤ 16 * (KK N lam * (2 * T * N)) := Nat.mul_le_mul_left _ (hA.trans hB)
    _ ≤ T * (N + 1) ^ 2 := hC
theorem dl_nonneg (lam : ℕ) : 0 ≤ dl lam :=
  inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
include h in
theorem eps_le_err (T : ℕ) (hT : T ≤ 2 ^ w) :
    16 * ∑ c ∈ (Finset.range (T + 1)).filter (fun c => due (2 ^ l0 lam) c = true),
      (nTv N lam (tj (2 ^ l0 lam) (KK N lam) c) : ℝ) ^ 2 * dl lam ≤ Headline.err w N lam T := by
  unfold Headline.err
  rw [if_pos hT, ← Finset.sum_mul, ← mul_assoc]
  have := eps_nat h T
  have hc : (16 : ℝ) * ∑ c ∈ (Finset.range (T + 1)).filter (fun c => due (2 ^ l0 lam) c = true),
      (nTv N lam (tj (2 ^ l0 lam) (KK N lam) c) : ℝ) ^ 2 ≤ (T : ℝ) * ((N : ℝ) + 1) ^ 2 := by
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc (dl_nonneg lam)
end budget
end Headline.HErr
end
section
set_option autoImplicit false
namespace Headline.WBud
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WHoist Headline.WChain Headline.WHyb
open Headline.HSched Headline.WSched Headline.HInst Headline.HErr
theorem sum_reindex {P0 : ℕ} (hP : 0 < P0) (T : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (T / P0), f (k + 1) =
      ∑ c ∈ (Finset.range (T + 1)).filter (fun c => due P0 c = true), f (c / P0) := by
  refine Finset.sum_nbij' (fun k => (k + 1) * P0) (fun c => c / P0 - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hb : (k + 1) * P0 ≤ T := (Nat.le_div_iff_mul_le hP).1 (by omega)
    simp only [Finset.mem_filter, Finset.mem_range, due, decide_eq_true_eq]
    exact ⟨by omega, Nat.mul_pos (by omega) hP, Nat.mul_mod_left _ _⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range, due, decide_eq_true_eq] at hc
    simp only [Finset.mem_range]
    have h1 : c / P0 ≤ T / P0 := Nat.div_le_div_right (by omega)
    have h2 : 1 ≤ c / P0 := by
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hc.2.2
      rw [Nat.mul_div_cancel_left q hP]
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hc
      · exact h
    omega
  · intro k _
    rw [Nat.mul_div_cancel _ hP]; omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range, due, decide_eq_true_eq] at hc
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hc.2.2
    rw [Nat.mul_div_cancel_left q hP]
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hc
    · rw [Nat.sub_add_cancel h, Nat.mul_comm]
  · intro k _
    rw [Nat.mul_div_cancel _ hP]
theorem epsX_nonneg (N lam X : ℕ) : 0 ≤ epsX N lam X :=
  mul_nonneg (sq_nonneg _) (dl_nonneg lam)
theorem eps_chain {w N lam : ℕ} (h : Hard w N lam) (T : ℕ) (hT : T ≤ 2 ^ w) :
    16 * ∑ k ∈ Finset.range (T / 2 ^ l0 lam), epsX N lam (k + 1) ≤ Headline.err w N lam T := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  rw [sum_reindex hP T (epsX N lam)]
  exact eps_le_err h T hT
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem hyb_close {w KR m₁ m₂ N lam : ℕ} (h : Hard w N lam) (P : WPar w KR m₁ m₂)
    (G : Glue P.Lab) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hTl : ∀ X, 1 ≤ X → X * 2 ^ l0 lam ≤ T → P.Tl X = TlS (2 ^ l0 lam) (KK N lam) T X)
    (τ : ℕ → ℕ) (hW : ∀ k < T / 2 ^ l0 lam, WorldX P (k + 1) (τ (k + 1)) (epsX N lam (k + 1)))
    (ω₀ : P.St) (h0 : ω₀.out = fun _ => zArr) {β : Type} (F : P.R → β) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world P 0 O (schedE (2 ^ l0 lam) (KK N lam) G T) ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world P (T / 2 ^ l0 lam) O (schedE (2 ^ l0 lam) (KK N lam) G T) ω₀ F)
      (Headline.err w N lam T / 16) := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  refine close_mono (chain_sched P hP (K_pos h) G T hTl τ (epsX N lam) (epsX_nonneg N lam) hW ω₀ h0 F) ?_
  have := eps_chain h T hT
  linarith
theorem tag_of {w KR : ℕ} (M : ℕ → Machine w KR) (tg b c : ℕ → ℕ)
    (hQ : ∀ i, QueriesWithin (M i) (tg i) (b i) (c i)) (X : ℕ) (hd : ∀ i, i ≠ X → tg i ≠ tg X) :
    ∀ O O' : Oracle w, (∀ x, (x 2 : ℕ) ≠ tg X → O x = O' x) → ∀ i, i ≠ X →
      (M i).run O = (M i).run O' ∧ Tape.detRun (M i) O = Tape.detRun (M i) O' := by
  intro O O' hO i hi
  have hO' : ∀ x, (x 2 : ℕ) = tg i → O x = O' x := fun x hx => hO x (by rw [hx]; exact hd i hi)
  exact ⟨Headline.RandAdv.run_congr (hQ i) hO', detRun_congr (hQ i) hO'⟩
theorem haltM_queries {w KR : ℕ} (τ b c : ℕ) : QueriesWithin (Headline.WHyb.haltM (w := w) (K := KR)) τ b c := by
  intro r x nx h; cases h
end Headline.WBud
end
section
set_option autoImplicit false
namespace Headline.WInst
set_option linter.constructorNameAsVariable false
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Lazy Headline.WOram Headline.WHoist Headline.WChain
open Headline.WHyb Headline.WMerge Headline.HSched Headline.WSched Headline.HInst Headline.RInst
open Headline.HBud Headline.WNoOv Headline.WBud Headline.HErr Equiv
theorem src_injL (K X : ℕ) (l : List ℕ) (hl : l = xs K X) :
    Function.Injective fun t : Fin l.length => bt K (X - 1) (l.get t) := by
  subst hl; exact src_inj K X
theorem src_disjL (K : ℕ) (hK : 0 < K) {X Y : ℕ} (hXY : X ≠ Y) (l l' : List ℕ) (hl : l = xs K X)
    (hl' : l' = xs K Y) (t : Fin l.length) (t' : Fin l'.length) :
    bt K (X - 1) (l.get t) ≠ bt K (Y - 1) (l'.get t') := by
  subst hl hl'; exact src_disj K hK hXY t t'
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem srcW_inj (X : ℕ) : Function.Injective (srcW hX hC h X) :=
  src_injL _ X _ (xsW_eq hX hC h X)
theorem srcW_disj {X Y : ℕ} (hXY : X ≠ Y) (t : Fin (xsW hX hC h X).length) (t' : Fin (xsW hX hC h Y).length) :
    srcW hX hC h X t ≠ srcW hX hC h Y t' :=
  src_disjL _ (K_pos h) hXY _ _ (xsW_eq hX hC h X) (xsW_eq hX hC h Y) t t'
variable (T : ℕ) (L : OL w (mS lam) (mS lam) (n1W hX hC h))
theorem tags (i : ℕ) : QueriesWithin (MW hX h i) (if i < 2 ^ w then i else 2 ^ w + i) 0 (2 ^ w) := by
  by_cases hi : i < 2 ^ w
  · simp only [MW, if_pos hi]; exact (mlv_spec hX h _ i hi).1
  · simp only [MW, if_neg hi]; exact haltM_queries _ _ _
noncomputable def worldX (hT : T ≤ 2 ^ w) (X : ℕ) (hX1 : 1 ≤ X) (hXT : X * 2 ^ l0 lam ≤ T) :
    WorldX (wpar hX hC h T L) X X (epsX N lam X) where
  m := (xsW hX hC h X).length
  s := srcW hX hC h X
  A := fun r out => Aof hC (layX hX hC h X) (L.d1 X r) (tabsOf (nW N lam) (srcW hX hC h X) out)
  law := fun r out => by
    have key : ∀ τ : (t : Fin (xsW hX hC h X).length) → Perm (Fin (nW N lam (srcW hX hC h X t))),
        tabsOf (nW N lam) (srcW hX hC h X)
          (actTO (wpar hX hC h T L) (srcW hX hC h X) (List.finRange _) τ out) =
        fun t => tabsOf (nW N lam) (srcW hX hC h X) out t ∘ ⇑(τ t) :=
      fun τ => tabs_actTO (wpar hX hC h T L) (srcW hX hC h X) (srcW_inj hX hC h X) τ out
    show ((PMF.uniformOfFintype ((t : Fin (xsW hX hC h X).length) →
        Perm (Fin (nW N lam (srcW hX hC h X t))))).bind fun τ =>
      (PMF.uniformOfFintype (MT hC (layX hX hC h X))).map fun u =>
        mOutT hC (layX hX hC h X) (L.base X r) (L.d1 X r) (tabsOf (nW N lam) (srcW hX hC h X)
          (actTO (wpar hX hC h T L) (srcW hX hC h X) (List.finRange _) τ out)) u) = _
    simp only [key]
    exact lawT hC (layX hX hC h X) (L.base X r) (L.d1 X r) (tabsOf (nW N lam) (srcW hX hC h X) out)
  loc := fun j hj t σ r out u => by
    have e := tabs_actO_off (wpar hX hC h T L) (srcW hX hC h j) (srcW hX hC h X t)
      (fun t' => srcW_disj hX hC h (by omega) t' t) σ out
    exact congrArg (fun tb => mOutT hC (layX hX hC h j) (L.base j r) (L.d1 j r) tb u) e
  tag := by
    have hP : 2 ≤ 2 ^ l0 lam := by
      have : 1 ≤ l0 lam := by unfold l0; omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l0 lam := Nat.pow_le_pow_right (by norm_num) this
    have hXw : X < 2 ^ w := by nlinarith
    have := tag_of (MW hX h) (fun i => if i < 2 ^ w then i else 2 ^ w + i) (fun _ => 0) (fun _ => 2 ^ w)
      (tags hX h) X (fun i hi => by
        show (if i < 2 ^ w then i else 2 ^ w + i) ≠ (if X < 2 ^ w then X else 2 ^ w + X)
        rw [if_pos hXw]; split_ifs <;> omega)
    simp only [if_pos hXw] at this
    exact this
  hyb := by
    have hP : 2 ≤ 2 ^ l0 lam := by
      have : 1 ≤ l0 lam := by unfold l0; omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l0 lam := Nat.pow_le_pow_right (by norm_num) this
    have hXw : X < 2 ^ w := by nlinarith
    have hh := Classical.choose_spec (Classical.choose_spec (hyb_ex hX h X))
    intro Pt S U β
    exact hh hXw
theorem wpar_Tl : (wpar hX hC h T L).Tl = TlS (2 ^ l0 lam) (KK N lam) T := by
  simp only [wpar]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem hyb_close_inst (hT : T ≤ 2 ^ w) (G : Glue L.Lab) (ω₀ : (wpar hX hC h T L).St)
    (h0 : ω₀.out = fun _ => zArr) {β : Type} (F : L.R → β) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (wpar hX hC h T L) 0 O (schedE (2 ^ l0 lam) (KK N lam) G T) ω₀ F)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (wpar hX hC h T L) (T / 2 ^ l0 lam) O (schedE (2 ^ l0 lam) (KK N lam) G T) ω₀ F)
      (Headline.err w N lam T / 16) := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  refine hyb_close h (wpar hX hC h T L) G T hT (fun X _ _ => congrFun (wpar_Tl hX hC h T L) X) id (fun k hk => ?_) ω₀ h0 F
  have hk' : (k + 1) * 2 ^ l0 lam ≤ T := (Nat.le_div_iff_mul_le hP).1 (by omega)
  exact worldX hX hC h T L hT (k + 1) (by omega) hk'
end inst
end Headline.WInst
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
variable (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
section inst
variable {N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem hyb_close_wol (T : ℕ) (hT : T ≤ 2 ^ w) (L : List Trace) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (wpar hX hC h T (wol P A (n1W hX hC h))) 0 O (schedE (2 ^ l0 lam) (KK N lam) glue T)
          (ω₀ (WR w) (r₀ L)) WR.h)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (wpar hX hC h T (wol P A (n1W hX hC h))) (T / 2 ^ l0 lam) O
          (schedE (2 ^ l0 lam) (KK N lam) glue T) (ω₀ (WR w) (r₀ L)) WR.h)
      (Headline.err w N lam T / 16) :=
  hyb_close_inst hX hC h T (wol P A (n1W hX hC h)) hT glue (ω₀ (WR w) (r₀ L)) rfl WR.h
end inst
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem hyb (A : Adversary w N) (T : ℕ) (hT : T ≤ 2 ^ w) (L : List Trace) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T 0 O L)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T (T / 2 ^ l0 lam) O L)
      (Headline.err w N lam T / 16) :=
  WOL.hyb_close_wol (PbI hX hC h (WRelQ.QI hX hC h)) A hX hC h T hT L
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution (A : Adversary w N) (T : ℕ) (hT : T ≤ 2 ^ w) (L : List Trace) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T 0 O L)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T (T / 2 ^ l0 lam) O L)
      (Headline.err w N lam T / 16) :=
  @Headline.Pub.hyb w N lam hX hC h A T hT L
