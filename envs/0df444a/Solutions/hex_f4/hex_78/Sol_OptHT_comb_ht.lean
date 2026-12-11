-- Prove2me | solution 1 for OptHT.comb_ht
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T19:24:38.322804+00:00
-- url     : https://prove2.me/submissions/16af2781-a33e-437d-8b98-133a44d68954

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_35.hex_49.Def_GirvingAKS_Bitonic_Correctness
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Theorems.hex_03.hex_e4.Thm_OptCompact_distribution
import Theorems.hex_46.hex_7a.Thm_OptHT_comb_ht_x
set_option autoImplicit false
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
def sh (A D a : ℕ) : ℕ := if a < A then a else a + D
def ush (A D a : ℕ) : ℕ := if a < A then a else a - D
theorem ush_sh (A D a : ℕ) : ush A D (sh A D a) = a := by
  unfold ush sh; split_ifs <;> omega
theorem sh_inj (A D : ℕ) : Function.Injective (sh A D) := fun a b h => by
  have := congrArg (ush A D) h; rwa [ush_sh, ush_sh] at this
theorem sh_not_mid (A D a : ℕ) : ¬ (A ≤ sh A D a ∧ sh A D a < A + D) := by
  unfold sh; split_ifs <;> omega
def shT (A D : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, sh A D e.2)
theorem shT_length (A D : ℕ) (t : Trace) : (shT A D t).length = t.length := by simp [shT]
def mg (A D : ℕ) (mem' : Mem w) (m : Mem w) : Mem w := fun a =>
  if a < A then m a else if a < A + D then mem' a else m (a - D)
theorem mg_comp (A D : ℕ) (mem' m : Mem w) : mg A D mem' m ∘ sh A D = m := by
  funext a; simp only [Function.comp, mg, sh]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem mg_self (A D : ℕ) (mem' : Mem w) : mg A D mem' (mem' ∘ sh A D) = mem' := by
  funext a; simp only [Function.comp, mg, sh]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem mg_update (A D : ℕ) (mem' m : Mem w) (a : ℕ) (v : Word w) :
    mg A D (Function.update mem' (sh A D a) v) m = mg A D mem' m := by
  funext b; simp only [mg]
  split_ifs with h1 h2
  · rfl
  · rw [Function.update_of_ne]
    intro e; exact sh_not_mid A D a ⟨by rw [← e]; omega, by rw [← e]; exact h2⟩
  · rfl
theorem update_comp_sh (A D : ℕ) (mem' : Mem w) (a : ℕ) (v : Word w) :
    Function.update mem' (sh A D a) v ∘ sh A D = Function.update (mem' ∘ sh A D) a v := by
  funext b; simp only [Function.comp]
  by_cases h : b = a
  · subst h; simp
  · rw [Function.update_of_ne (fun e => h (sh_inj A D e)), Function.update_of_ne h]; rfl
variable (hK : K ≤ K')
def rd (r' : Regs w K') : Regs w K := fun i => r' (Fin.castLE (by omega) i)
def ext (r' : Regs w K') (r : Regs w K) : Regs w K' := fun i =>
  if h : (i : ℕ) < K + 3 then r ⟨i, h⟩ else r' i
theorem rd_ext (r' : Regs w K') (r : Regs w K) : rd hK (ext r' r) = r := by
  funext i; simp [rd, ext, i.isLt]
theorem ext_ext (r' : Regs w K') (r1 r2 : Regs w K) : ext (ext r' r1) r2 = ext r' r2 := by
  funext i; simp only [ext]; split_ifs <;> rfl
theorem ext_rd (r' : Regs w K') : ext r' (rd hK r') = r' := by
  funext i; simp only [ext, rd]; split_ifs <;> rfl
theorem ext_lo (r' : Regs w K') (r : Regs w K) (i : Fin (K' + 3)) (hi : (i : ℕ) < 3) :
    ext r' r i = r ⟨i, by omega⟩ := by
  simp only [ext]; rw [dif_pos (by omega)]
end CombX.Wrap
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε
theorem close_of_eq {α : Type*} {p q : PMF α} (h : p = q) {ε : ℝ} (hε : 0 ≤ ε) : Close p q ε :=
  h ▸ close_refl p hε
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
namespace Machine
theorem run_zero (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) :
    M.run O 0 r m = PMF.pure none := rfl
theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]
theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]
theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]
end Machine
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h
theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)
theorem run_eq {r m r' m' t k} (h : DetExec M O r m r' m' t k) (hh : M.step r' = .halt) :
    ∀ f, k < f → M.run O f r m = PMF.pure (some (r', m', t)) := by
  induction h with
  | refl r m =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact Machine.run_succ_halt M O g _ _ hh
  | read hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_read M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_write M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_skip M O g _ _ hs, ih hh g (by omega)]
  | query hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_query M O g _ _ hs, ih hh g (by omega)]
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring
end DetExec
end OblivRAMLib
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM
variable {w : ℕ}
theorem eq_pure_of_supp {α : Type*} (p : PMF α) (a : α) (h : ∀ b ∈ p.support, b = a) :
    p = PMF.pure a := by
  have hs : p.support = {a} := by
    ext b
    constructor
    · intro hb; exact h b hb
    · rintro rfl
      obtain ⟨c, hc⟩ := p.support_nonempty
      have := h c hc; subst this; exact hc
  ext b
  by_cases hb : b = a
  · subst hb; rw [PMF.pure_apply_self]; exact (PMF.apply_eq_one_iff p b).2 hs
  · rw [PMF.pure_apply_of_ne _ _ hb]
    exact (PMF.apply_eq_zero_iff p b).2 (by rw [hs]; simpa using hb)
theorem run_none_pred {K : ℕ} (M : Machine w K) (O : Oracle w) :
    ∀ (g : ℕ) (r : Regs w K) (m : Mem w), M.run O (g + 1) r m = PMF.pure none →
      M.run O g r m = PMF.pure none := by
  intro g
  induction g with
  | zero => intro r m _; rfl
  | succ g ih =>
    intro r m h
    cases hs : M.step r with
    | halt =>
      rw [run_succ_halt M O _ r m hs] at h
      exact absurd (congrArg (fun p => p (some (r, m, []))) h) (by simp)
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      have h1 : M.run O (g + 1) (nx (m a)) m = PMF.pure none := by
        apply eq_pure_of_supp
        intro b hb
        rcases b with _ | x
        · rfl
        · have : some (x.1, x.2.1, (false, a) :: x.2.2) ∈ (PMF.map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2))
              (M.run O (g + 1) (nx (m a)) m)).support := by
            rw [PMF.support_map]; exact ⟨some x, hb, rfl⟩
          rw [h] at this; simp at this
      rw [ih _ _ h1, PMF.pure_map]; rfl
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      have h1 : M.run O (g + 1) nx (Function.update m a v) = PMF.pure none := by
        apply eq_pure_of_supp
        intro b hb
        rcases b with _ | x
        · rfl
        · have : some (x.1, x.2.1, (true, a) :: x.2.2) ∈ (PMF.map (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2))
              (M.run O (g + 1) nx (Function.update m a v))).support := by
            rw [PMF.support_map]; exact ⟨some x, hb, rfl⟩
          rw [h] at this; simp at this
      rw [ih _ _ h1, PMF.pure_map]; rfl
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      have h1 : ∀ i, M.run O (g + 1) (nx i) m = PMF.pure none := by
        intro i
        apply eq_pure_of_supp
        intro b hb
        have : b ∈ (@PMF.bind _ _ (@PMF.uniformOfFintype (Fin k) _ ⟨⟨0, hk⟩⟩)
            fun i => M.run O (g + 1) (nx i) m).support := by
          rw [PMF.mem_support_bind_iff]; exact ⟨i, by simp, hb⟩
        rw [h] at this; simpa using this
      simp only [fun i => ih _ _ (h1 i)]
      exact PMF.bind_const _ _
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      exact ih _ _ h
theorem run_none_le {K : ℕ} (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) (g : ℕ)
    (h : M.run O g r m = PMF.pure none) : ∀ g', g' ≤ g → M.run O g' r m = PMF.pure none := by
  induction g with
  | zero => intro g' hg; rw [Nat.le_zero.1 hg]; rfl
  | succ g ih =>
    intro g' hg
    rcases Nat.lt_or_ge g' (g + 1) with hlt | hge
    · exact ih (run_none_pred M O g r m h) g' (by omega)
    · rw [show g' = g + 1 by omega]; exact h
variable (hK : 990 ≤ 1021)
def inOp (M : Machine w 990) (A D : ℕ) (retF : Regs w 1021 → Regs w 1021) (r : Regs w 1021) :
    Op w 1021 :=
  match M.step (rd hK r) with
  | .read a nx => .read (sh A D a) (fun v => ext r (nx v))
  | .write a v nx => .write (sh A D a) v (ext r nx)
  | .sample m hm nx => .sample m hm (fun i => ext r (nx i))
  | .query x nx => .query x (fun v => ext r (nx v))
  | .halt => .sample 1 Nat.one_pos (fun _ => retF r)
noncomputable def contI (N : Machine w 1021) (O : Oracle w) (G A D : ℕ)
    (retF : Regs w 1021 → Regs w 1021) (r : Regs w 1021) (mem : Mem w) :
    Option (Regs w 990 × Mem w × Trace) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (ri, mi, ti) => (N.run O G (retF (ext r ri)) (mg A D mem mi)).map (prependOut (shT A D ti))
section sim
variable (N : Machine w 1021) (M : Machine w 990) (O : Oracle w) (A D G : ℕ)
  (retF : Regs w 1021 → Regs w 1021) (InPh : Regs w 1021 → Prop)
  (hP : ∀ r (ri : Regs w 990), InPh r → InPh (ext r ri))
  (hst : ∀ r, InPh r → N.step r = inOp hK M A D retF r)
  (hpost0 : ∀ r mem, InPh r → ∀ g, g < G → N.run O g (retF r) mem = PMF.pure none)
  (hpost1 : ∀ r mem, InPh r → ∀ e, N.run O (G + e) (retF r) mem = N.run O G (retF r) mem)
include hP hst hpost0 in
theorem sim_none : ∀ g, g ≤ G → ∀ r mem, InPh r → N.run O g r mem = PMF.pure none := by
  intro g
  induction g with
  | zero => intro _ r mem _; rfl
  | succ g ih =>
    intro hg r mem hr
    have hs := hst r hr
    cases hM : M.step (rd hK r) with
    | halt =>
      have : N.step r = .sample 1 Nat.one_pos (fun _ => retF r) := by rw [hs]; simp [inOp, hM]
      rw [run_succ_skip N O _ r mem this]
      exact hpost0 r mem hr g (by omega)
    | read a nx =>
      have : N.step r = .read (sh A D a) (fun v => ext r (nx v)) := by rw [hs]; simp [inOp, hM]
      rw [run_succ_read N O _ r mem this, ih (by omega) _ mem (hP r _ hr), PMF.pure_map]; rfl
    | write a v nx =>
      have : N.step r = .write (sh A D a) v (ext r nx) := by rw [hs]; simp [inOp, hM]
      rw [run_succ_write N O _ r mem this, ih (by omega) _ _ (hP r _ hr), PMF.pure_map]; rfl
    | sample k hk nx =>
      have : N.step r = .sample k hk (fun i => ext r (nx i)) := by rw [hs]; simp [inOp, hM]
      rw [run_succ_sample N O _ r mem this]
      simp only [fun i => ih (by omega) (ext r (nx i)) mem (hP r _ hr)]
      exact PMF.bind_const _ _
    | query x nx =>
      have : N.step r = .query x (fun v => ext r (nx v)) := by rw [hs]; simp [inOp, hM]
      rw [run_succ_query N O _ r mem this]
      exact ih (by omega) _ mem (hP r _ hr)
include hP hst hpost0 hpost1 in
theorem sim_run : ∀ F r mem, InPh r →
    N.run O (F + G) r mem =
      (M.run O F (rd hK r) (mem ∘ sh A D)).bind (contI N O G A D retF r mem) := by
  intro F
  induction F with
  | zero =>
    intro r mem hr
    rw [Nat.zero_add, sim_none hK N M O A D G retF InPh hP hst hpost0 G le_rfl r mem hr, run_zero,
      PMF.pure_bind]
    rfl
  | succ F ih =>
    intro r mem hr
    have hs := hst r hr
    cases hM : M.step (rd hK r) with
    | halt =>
      have : N.step r = .sample 1 Nat.one_pos (fun _ => retF r) := by rw [hs]; simp [inOp, hM]
      rw [show F + 1 + G = (G + F) + 1 by omega, run_succ_skip N O _ r mem this, hpost1 r mem hr,
        run_succ_halt M O _ _ _ hM, PMF.pure_bind]
      simp only [contI, ext_rd, mg_self, shT, List.map_nil]
      rw [prependOut_nil, PMF.map_id]
    | read a nx =>
      have : N.step r = .read (sh A D a) (fun v => ext r (nx v)) := by rw [hs]; simp [inOp, hM]
      rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_read N O _ r mem this,
        ih _ mem (hP r _ hr), run_succ_read M O _ _ _ hM, rd_ext, PMF.map_bind, PMF.bind_map]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp only [contI, Function.comp_apply, Option.map_none, PMF.pure_map]
      · simp only [contI, Function.comp_apply, Option.map_some, ext_ext, PMF.map_comp]
        congr 1; funext z; rcases z with _ | ⟨a1, a2, a3⟩ <;> simp [prependOut, shT]
    | write a v nx =>
      have : N.step r = .write (sh A D a) v (ext r nx) := by rw [hs]; simp [inOp, hM]
      rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_write N O _ r mem this,
        ih _ _ (hP r _ hr), run_succ_write M O _ _ _ hM, rd_ext, PMF.map_bind, PMF.bind_map,
        update_comp_sh]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp only [contI, Function.comp_apply, Option.map_none, PMF.pure_map]
      · simp only [contI, Function.comp_apply, Option.map_some, ext_ext, PMF.map_comp, mg_update]
        congr 1; funext z; rcases z with _ | ⟨a1, a2, a3⟩ <;> simp [prependOut, shT]
    | sample k hk nx =>
      have : N.step r = .sample k hk (fun i => ext r (nx i)) := by rw [hs]; simp [inOp, hM]
      rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_sample N O _ r mem this,
        run_succ_sample M O _ _ _ hM, PMF.bind_bind]
      congr 1; funext i
      rw [ih _ mem (hP r _ hr), rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contI, ext_ext]
    | query x nx =>
      have : N.step r = .query x (fun v => ext r (nx v)) := by rw [hs]; simp [inOp, hM]
      rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_query N O _ r mem this,
        run_succ_query M O _ _ _ hM, ih _ mem (hP r _ hr), rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contI, ext_ext]
end sim
theorem DetExec.run_short {K : ℕ} {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) : ∀ g, g ≤ k → M.run O g r m = PMF.pure none := by
  induction h with
  | refl r m => intro g hg; rw [Nat.le_zero.1 hg]; rfl
  | read hs _ ih =>
    intro g hg
    rcases g with _ | g
    · rfl
    rw [Machine.run_succ_read _ O g _ _ hs, ih g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro g hg
    rcases g with _ | g
    · rfl
    rw [Machine.run_succ_write _ O g _ _ hs, ih g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro g hg
    rcases g with _ | g
    · rfl
    rw [Machine.run_succ_skip _ O g _ _ hs, ih g (by omega)]
  | query hs _ ih =>
    intro g hg
    rcases g with _ | g
    · rfl
    rw [Machine.run_succ_query _ O g _ _ hs, ih g (by omega)]
end WrapC
end
section
namespace OblivRAMLib
theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp
variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
end OblivRAMLib
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 1021
def iR : Fin (1021 + 3) := 1020
def iGh : Fin (1021 + 3) := 1021
def iJ : Fin (1021 + 3) := 1022
def iG : Fin (1021 + 3) := 1023
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (1021 + 3) := ⟨(3 + j) % 1024, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (1021 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instFlatX1 : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
instance instFlatX2 (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 1021 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)
def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0
def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))
def circTrace (c : Circ w) : Trace := c.flatMap gateTrace
theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 1021) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 1024 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (1021 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (1021 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 1021) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end PerfORAM.EmbedR
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT
variable {w : ℕ}
abbrev R1 (w : ℕ) := Regs w 1021
def wv (w a : ℕ) : Word w := Word.ofNat w a
theorem h990 : 990 ≤ 1021 := by norm_num
def iPh : Fin (1021 + 3) := ⟨993, by norm_num⟩
def iPc : Fin (1021 + 3) := ⟨994, by norm_num⟩
def iKd : Fin (1021 + 3) := ⟨995, by norm_num⟩
def iLi : Fin (1021 + 3) := ⟨996, by norm_num⟩
def iLs : Fin (1021 + 3) := ⟨997, by norm_num⟩
def iB0 : Fin (1021 + 3) := ⟨998, by norm_num⟩
def iB1 : Fin (1021 + 3) := ⟨999, by norm_num⟩
def iB2 : Fin (1021 + 3) := ⟨1000, by norm_num⟩
def iFd : Fin (1021 + 3) := ⟨1001, by norm_num⟩
def iFv : Fin (1021 + 3) := ⟨1002, by norm_num⟩
def iPd : Fin (1021 + 3) := ⟨1003, by norm_num⟩
structure WP (w : ℕ) where
  n : ℕ
  m : ℕ
  m1 : ℕ
  A : ℕ
  D : ℕ
  pB : ℕ
  pL : ℕ
  pE : ℕ
  cM : PerfORAM.EmbedR.Circ w
def kOf (r : R1 w) : ℕ := if r 0 = Word.zero w then 0 else if r 0 = wv w 1 then 1 else 2
def padOf (P : WP w) (k : ℕ) : ℕ := if k = 0 then P.pB else if k = 1 then P.pL else P.pE
def startR (P : WP w) (r : R1 w) : R1 w :=
  Function.update (Function.update (Function.update (Function.update r iPh (wv w 1)) iPc
    (wv w (padOf P (kOf r)))) iKd (wv w (kOf r))) iPd (wv w (padOf P (kOf r) / 2 ^ w))
def afterPad (r : R1 w) : R1 w :=
  if (r iKd).val = 1 then Function.update r iPh (wv w 4) else Function.update r iPh (wv w 2)
def padHi (r : R1 w) : R1 w :=
  Function.update (Function.update r iPd (wv w ((r iPd).val - 1))) iPc (wv w (2 ^ w - 1))
def finR (r : R1 w) (x0 x1 : Word w) : R1 w := fun i =>
  if 993 ≤ i.val then Word.zero w else if i.val = 2 then wv w 4 else if i.val = 0 then x0
  else if i.val = 1 then x1 else r i
def mergeSt : R1 w := fun i => if i = iPh then wv w 5 else Word.zero w
def retF (r : R1 w) : R1 w :=
  if (r iKd).val = 0 then Function.update r iPh (wv w 3)
  else if (r iKd).val = 1 then
    finR r (if (r iFd).val ≠ 0 then wv w 1 else r 0) (if (r iFd).val ≠ 0 then r iFv else r 1)
  else mergeSt
def copyG (_k _fl b0 b1 b2 : Word w) : Fin 3 → Word w :=
  if b0 = wv w 1 then ![wv w 1, b1, b2] else fun _ => Word.zero w
def mtW (k fl b0 b1 : Word w) : Prop := fl = wv w 1 ∧ b0 ≠ Word.zero w ∧ b1 = k
instance instFlatX3 (k fl b0 b1 : Word w) : Decidable (mtW k fl b0 b1) := by unfold mtW; infer_instance
def scanG (k fl b0 b1 b2 : Word w) : Fin 3 → Word w :=
  ![if mtW k fl b0 b1 then wv w 2 else b0, b1, b2]
def scanUpd (m1 : ℕ) (r : R1 w) : R1 w :=
  if mtW (r 1) (r 2) (r iB0) (r iB1) ∧ (r iFd).val = 0 then
    Function.update (Function.update r iFd (if (r iLi).val < m1 then wv w 1 else wv w 2)) iFv (r iB2)
  else r
def scanExit (r : R1 w) : R1 w :=
  Function.update (Function.update r iPh (wv w 2)) 2
    (if (r iFd).val = 1 then wv w 2 else if (r iFd).val = 2 then wv w 3 else r 2)
def nxtS (r : R1 w) (i : ℕ) : R1 w :=
  Function.update (Function.update (Function.update (Function.update (Function.update r
    iLi (wv w i)) iLs (Word.zero w)) iB0 (Word.zero w)) iB1 (Word.zero w)) iB2 (Word.zero w)
def slotOp (src dst m : ℕ) (gF : Word w → Word w → Word w → Word w → Word w → Fin 3 → Word w)
    (upd exitF : R1 w → R1 w) (r : R1 w) : Op w 1021 :=
  if (r iLs).val = 0 then
    if (r iLi).val < m then
      .read (src + 3 * (r iLi).val) (fun v => Function.update (Function.update r iB0 v) iLs (wv w 1))
    else .sample 1 Nat.one_pos (fun _ => exitF r)
  else if (r iLs).val = 1 then
    .read (src + 3 * (r iLi).val + 1) (fun v => Function.update (Function.update r iB1 v) iLs (wv w 2))
  else if (r iLs).val = 2 then
    .read (src + 3 * (r iLi).val + 2) (fun v => Function.update (Function.update r iB2 v) iLs (wv w 3))
  else if (r iLs).val = 3 then
    .write (dst + 3 * (r iLi).val) (gF (r 1) (r 2) (r iB0) (r iB1) (r iB2) 0)
      (Function.update r iLs (wv w 4))
  else if (r iLs).val = 4 then
    .write (dst + 3 * (r iLi).val + 1) (gF (r 1) (r 2) (r iB0) (r iB1) (r iB2) 1)
      (Function.update r iLs (wv w 5))
  else
    .write (dst + 3 * (r iLi).val + 2) (gF (r 1) (r 2) (r iB0) (r iB1) (r iB2) 2)
      (nxtS (upd r) ((r iLi).val + 1))
def wrapCE (c : PerfORAM.EmbedR.Circ w) (A : R1 w → R1 w) (r : R1 w) : Op w 1021 :=
  match PerfORAM.EmbedR.embedStep c r with
  | .halt => .sample 1 Nat.one_pos (fun _ => A r)
  | op => op
def finKeep (r : R1 w) : R1 w := finR r (r 0) (r 1)
def Wstep (P : WP w) (M : Machine w 990) (r : R1 w) : Op w 1021 :=
  if (r iPh).val = 0 then
    if r 2 = wv w 4 then .halt else .sample 1 Nat.one_pos (fun _ => startR P r)
  else if (r iPh).val = 1 then
    if (r iPc).val = 0 then
      if (r iPd).val = 0 then .sample 1 Nat.one_pos (fun _ => afterPad r)
      else .sample 1 Nat.one_pos (fun _ => padHi r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r iPc (wv w ((r iPc).val - 1)))
  else if (r iPh).val = 2 then inOp h990 M P.A P.D retF r
  else if (r iPh).val = 3 then slotOp (3 * P.n) P.A P.m copyG id finKeep r
  else if (r iPh).val = 4 then slotOp P.A P.A P.m scanG (scanUpd P.m1) scanExit r
  else if (r iPh).val = 5 then wrapCE P.cM finKeep r
  else .halt
def W (P : WP w) (M : Machine w 990) : Machine w 1021 := ⟨Wstep P M⟩
section sel
variable (P : WP w) (M : Machine w 990) (r : R1 w)
theorem sel_halt (h0 : (r iPh).val = 0) (h2 : r 2 = wv w 4) : (W P M).step r = .halt := by
  simp [W, Wstep, h0, h2]
theorem sel_start (h0 : (r iPh).val = 0) (h2 : r 2 ≠ wv w 4) :
    (W P M).step r = .sample 1 Nat.one_pos (fun _ => startR P r) := by
  simp [W, Wstep, h0, h2]
theorem sel_pad0 (h1 : (r iPh).val = 1) (hc : (r iPc).val = 0) (hd : (r iPd).val = 0) :
    (W P M).step r = .sample 1 Nat.one_pos (fun _ => afterPad r) := by
  simp [W, Wstep, h1, hc, hd]
theorem sel_padHi (h1 : (r iPh).val = 1) (hc : (r iPc).val = 0) (hd : (r iPd).val ≠ 0) :
    (W P M).step r = .sample 1 Nat.one_pos (fun _ => padHi r) := by
  simp [W, Wstep, h1, hc, hd]
theorem sel_pad (h1 : (r iPh).val = 1) (hc : (r iPc).val ≠ 0) :
    (W P M).step r = .sample 1 Nat.one_pos (fun _ => Function.update r iPc (wv w ((r iPc).val - 1))) := by
  simp [W, Wstep, h1, hc]
theorem sel_in (h : (r iPh).val = 2) : (W P M).step r = inOp h990 M P.A P.D retF r := by
  simp [W, Wstep, h]
theorem sel_copy (h : (r iPh).val = 3) :
    (W P M).step r = slotOp (3 * P.n) P.A P.m copyG id finKeep r := by
  simp [W, Wstep, h]
theorem sel_scan (h : (r iPh).val = 4) :
    (W P M).step r = slotOp P.A P.A P.m scanG (scanUpd P.m1) scanExit r := by
  simp [W, Wstep, h]
theorem sel_merge (h : (r iPh).val = 5) : (W P M).step r = wrapCE P.cM finKeep r := by
  simp [W, Wstep, h]
end sel
theorem wv_val {a : ℕ} (h : a < 2 ^ w) : (wv w a).val = a := Nat.mod_eq_of_lt h
theorem zero_val : (Word.zero w).val = 0 := rfl
theorem lt_pw (hw : 3 ≤ w) {a : ℕ} (ha : a < 8) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem wv_inj (hw : 3 ≤ w) {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a ≠ b) : wv w a ≠ wv w b := by
  intro e; apply h
  have := congrArg Fin.val e
  rwa [wv_val (lt_pw hw ha), wv_val (lt_pw hw hb)] at this
theorem zero_eq_wv : Word.zero w = wv w 0 := by
  unfold wv Word.ofNat Word.zero; simp
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT
variable {w : ℕ}
def slotTr (src dst i : ℕ) : Trace :=
  [(false, src + 3 * i), (false, src + 3 * i + 1), (false, src + 3 * i + 2),
    (true, dst + 3 * i), (true, dst + 3 * i + 1), (true, dst + 3 * i + 2)]
def loopTr (src dst m : ℕ) : Trace := (List.range m).flatMap (slotTr src dst)
theorem loopTr_length (src dst m : ℕ) : (loopTr src dst m).length = 6 * m := by
  unfold loopTr
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [slotTr]; ring
def r5 (r : R1 w) (v0 v1 v2 : Word w) : R1 w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update r iB0 v0) iLs (wv w 1)) iB1 v1) iLs (wv w 2))
      iB2 v2) iLs (wv w 3)) iLs (wv w 4)) iLs (wv w 5)
section loop
variable (src dst m : ℕ) (gF : Word w → Word w → Word w → Word w → Word w → Fin 3 → Word w)
  (upd : R1 w → R1 w)
def loopR (mem : Mem w) (r0 : R1 w) : ℕ → R1 w
  | 0 => r0
  | j + 1 => nxtS (upd (r5 (loopR mem r0 j) (mem (src + 3 * j)) (mem (src + 3 * j + 1))
      (mem (src + 3 * j + 2)))) (j + 1)
def loopM (mem : Mem w) (k fl : Word w) (j : ℕ) : Mem w := fun a =>
  if h : dst ≤ a ∧ a < dst + 3 * j then
    gF k fl (mem (src + 3 * ((a - dst) / 3))) (mem (src + 3 * ((a - dst) / 3) + 1))
      (mem (src + 3 * ((a - dst) / 3) + 2)) ⟨(a - dst) % 3, Nat.mod_lt _ (by norm_num)⟩
  else mem a
theorem loopM_zero (mem : Mem w) (k fl : Word w) : loopM src dst gF mem k fl 0 = mem := by
  funext a; simp [loopM]
theorem loopM_src (hd : src = dst ∨ src + 3 * m ≤ dst) (mem : Mem w) (k fl : Word w) (j : ℕ)
    (hj : j < m) (c : ℕ) (hc : c < 3) : loopM src dst gF mem k fl j (src + 3 * j + c) = mem (src + 3 * j + c) := by
  unfold loopM; rw [dif_neg (by omega)]
theorem loopM_succ (mem : Mem w) (k fl : Word w) (j : ℕ) :
    loopM src dst gF mem k fl (j + 1) =
      Function.update (Function.update (Function.update (loopM src dst gF mem k fl j) (dst + 3 * j)
        (gF k fl (mem (src + 3 * j)) (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)) 0))
        (dst + 3 * j + 1) (gF k fl (mem (src + 3 * j)) (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)) 1))
        (dst + 3 * j + 2) (gF k fl (mem (src + 3 * j)) (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)) 2) := by
  funext a
  by_cases h2 : a = dst + 3 * j + 2
  · subst h2; rw [Function.update_self]; unfold loopM; rw [dif_pos (by omega)]
    have e1 : (dst + 3 * j + 2 - dst) / 3 = j := by omega
    simp only [e1]; congr 1; ext; simp; omega
  rw [Function.update_of_ne h2]
  by_cases h1 : a = dst + 3 * j + 1
  · subst h1; rw [Function.update_self]; unfold loopM; rw [dif_pos (by omega)]
    have e1 : (dst + 3 * j + 1 - dst) / 3 = j := by omega
    simp only [e1]; congr 1; ext; simp; omega
  rw [Function.update_of_ne h1]
  by_cases h0 : a = dst + 3 * j
  · subst h0; rw [Function.update_self]; unfold loopM; rw [dif_pos (by omega)]
    have e1 : (dst + 3 * j - dst) / 3 = j := by omega
    simp only [e1]; congr 1; ext; simp
  rw [Function.update_of_ne h0]
  unfold loopM
  by_cases ha : dst ≤ a ∧ a < dst + 3 * j
  · rw [dif_pos ha, dif_pos (by omega)]
  · rw [dif_neg ha, dif_neg (by omega)]
variable (exitF : R1 w → R1 w) (N : Machine w 1021) (O : Oracle w) (ph : ℕ)
  (hst : ∀ r : R1 w, (r iPh).val = ph → N.step r = slotOp src dst m gF upd exitF r)
  (hupd : ∀ r : R1 w, upd r iPh = r iPh ∧ upd r 1 = r 1 ∧ upd r 2 = r 2)
theorem nxtS_val {r : R1 w} {i : ℕ} (hi : i < 2 ^ w) :
    (nxtS r i iLi).val = i ∧ (nxtS r i iLs).val = 0 ∧ nxtS r i iPh = r iPh ∧ nxtS r i 1 = r 1 ∧
      nxtS r i 2 = r 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [nxtS, iLi, iLs, iB0, iB1, iB2, iPh, wv_val hi, zero_val]
theorem r5_val (r : R1 w) (v0 v1 v2 : Word w) :
    r5 r v0 v1 v2 iPh = r iPh ∧ r5 r v0 v1 v2 1 = r 1 ∧ r5 r v0 v1 v2 2 = r 2 ∧
      r5 r v0 v1 v2 iLi = r iLi ∧ r5 r v0 v1 v2 iB0 = v0 ∧ r5 r v0 v1 v2 iB1 = v1 ∧
      r5 r v0 v1 v2 iB2 = v2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [r5, iPh, iLi, iLs, iB0, iB1, iB2]
include hst hupd in
theorem slot_det (hw : 3 ≤ w) (r : R1 w) (mem : Mem w) (i : ℕ) (hph : (r iPh).val = ph)
    (hi : (r iLi).val = i) (him : i < m) (hs : (r iLs).val = 0) (hm : m < 2 ^ w) :
    DetExec N O r mem
      (nxtS (upd (r5 r (mem (src + 3 * i)) (mem (src + 3 * i + 1)) (mem (src + 3 * i + 2)))) (i + 1))
      (Function.update (Function.update (Function.update mem (dst + 3 * i)
        (gF (r 1) (r 2) (mem (src + 3 * i)) (mem (src + 3 * i + 1)) (mem (src + 3 * i + 2)) 0))
        (dst + 3 * i + 1) (gF (r 1) (r 2) (mem (src + 3 * i)) (mem (src + 3 * i + 1)) (mem (src + 3 * i + 2)) 1))
        (dst + 3 * i + 2) (gF (r 1) (r 2) (mem (src + 3 * i)) (mem (src + 3 * i + 1)) (mem (src + 3 * i + 2)) 2))
      (slotTr src dst i) 6 := by
  have v : ∀ a, a < 8 → (wv w a).val = a := fun a ha => wv_val (lt_pw hw ha)
  set v0 := mem (src + 3 * i)
  set v1 := mem (src + 3 * i + 1)
  set v2 := mem (src + 3 * i + 2)
  set s1 := Function.update (Function.update r iB0 v0) iLs (wv w 1) with hs1
  set s2 := Function.update (Function.update s1 iB1 v1) iLs (wv w 2) with hs2
  set s3 := Function.update (Function.update s2 iB2 v2) iLs (wv w 3) with hs3
  set s4 := Function.update s3 iLs (wv w 4) with hs4
  have e5 : r5 r v0 v1 v2 = Function.update s4 iLs (wv w 5) := rfl
  have hph' : ∀ s : R1 w, s iPh = r iPh → (s iPh).val = ph := fun s h => by rw [h]; exact hph
  have st0 : N.step r = .read (src + 3 * i) (fun v => Function.update (Function.update r iB0 v) iLs (wv w 1)) := by
    rw [hst r hph]; unfold slotOp; rw [if_pos hs, if_pos (by omega), hi]
  have st1 : N.step s1 = .read (src + 3 * i + 1) (fun v => Function.update (Function.update s1 iB1 v) iLs (wv w 2)) := by
    rw [hst s1 (hph' _ (by simp [hs1, iPh, iB0, iLs]))]; unfold slotOp
    have a1 : (s1 iLs).val = 1 := by simp [hs1, v 1 (by norm_num)]
    have a2 : (s1 iLi).val = i := by simp only [hs1, Function.update_apply, show iLi ≠ iB0 by decide, show iLi ≠ iLs by decide, if_false, hi]
    rw [if_neg (by omega), if_pos a1, a2]
  have st2 : N.step s2 = .read (src + 3 * i + 2) (fun v => Function.update (Function.update s2 iB2 v) iLs (wv w 3)) := by
    rw [hst s2 (hph' _ (by simp [hs2, hs1, iPh, iB0, iB1, iLs]))]; unfold slotOp
    have a1 : (s2 iLs).val = 2 := by simp [hs2, v 2 (by norm_num)]
    have a2 : (s2 iLi).val = i := by simp only [hs2, hs1, Function.update_apply, show iLi ≠ iB0 by decide, show iLi ≠ iB1 by decide, show iLi ≠ iLs by decide, if_false, hi]
    rw [if_neg (by omega), if_neg (by omega), if_pos a1, a2]
  have g3 : ∀ j, gF (s3 1) (s3 2) (s3 iB0) (s3 iB1) (s3 iB2) j = gF (r 1) (r 2) v0 v1 v2 j := by
    intro j; simp [hs3, hs2, hs1, iB0, iB1, iB2, iLs]
  have st3 : N.step s3 = .write (dst + 3 * i) (gF (r 1) (r 2) v0 v1 v2 0) s4 := by
    rw [hst s3 (hph' _ (by simp [hs3, hs2, hs1, iPh, iB0, iB1, iB2, iLs]))]; unfold slotOp
    have a1 : (s3 iLs).val = 3 := by simp [hs3, v 3 (by norm_num)]
    have a2 : (s3 iLi).val = i := by simp only [hs3, hs2, hs1, Function.update_apply, show iLi ≠ iB0 by decide, show iLi ≠ iB1 by decide, show iLi ≠ iB2 by decide, show iLi ≠ iLs by decide, if_false, hi]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos a1, a2, g3]
  have st4 : N.step s4 = .write (dst + 3 * i + 1) (gF (r 1) (r 2) v0 v1 v2 1) (r5 r v0 v1 v2) := by
    rw [hst s4 (hph' _ (by simp [hs4, hs3, hs2, hs1, iPh, iB0, iB1, iB2, iLs]))]; unfold slotOp
    have a1 : (s4 iLs).val = 4 := by simp [hs4, v 4 (by norm_num)]
    have a2 : (s4 iLi).val = i := by simp only [hs4, hs3, hs2, hs1, Function.update_apply, show iLi ≠ iB0 by decide, show iLi ≠ iB1 by decide, show iLi ≠ iB2 by decide, show iLi ≠ iLs by decide, if_false, hi]
    have g4 : ∀ j, gF (s4 1) (s4 2) (s4 iB0) (s4 iB1) (s4 iB2) j = gF (r 1) (r 2) v0 v1 v2 j := by
      intro j; rw [← g3 j]; simp [hs4, iB0, iB1, iB2, iLs]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos a1, a2, g4, e5]
  have st5 : N.step (r5 r v0 v1 v2) = .write (dst + 3 * i + 2) (gF (r 1) (r 2) v0 v1 v2 2)
      (nxtS (upd (r5 r v0 v1 v2)) (i + 1)) := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := r5_val r v0 v1 v2
    rw [hst _ (hph' _ b1)]; unfold slotOp
    have a1 : ((r5 r v0 v1 v2) iLs).val = 5 := by simp [r5, v 5 (by norm_num)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      b2, b3, b4, b5, b6, b7, hi]
  have hs2v : s2 = Function.update (Function.update s1 iB1 (mem (src + 3 * i + 1))) iLs (wv w 2) := rfl
  refine (DetExec.read st0 (DetExec.read st1 (DetExec.read st2 (DetExec.write st3
    (DetExec.write st4 (DetExec.write st5 (DetExec.refl _ _))))))).cast ?_ rfl
  rfl
include hst hupd in
theorem loop_det (hw : 3 ≤ w) (hd : src = dst ∨ src + 3 * m ≤ dst) (hm : m < 2 ^ w) (r0 : R1 w)
    (mem : Mem w) (hph : (r0 iPh).val = ph) (hi : (r0 iLi).val = 0) (hs : (r0 iLs).val = 0) :
    ∀ j, j ≤ m → DetExec N O r0 mem (loopR src upd mem r0 j) (loopM src dst gF mem (r0 1) (r0 2) j)
      ((List.range j).flatMap (slotTr src dst)) (6 * j) ∧
      ((loopR src upd mem r0 j) iPh).val = ph ∧ ((loopR src upd mem r0 j) iLi).val = j ∧
      ((loopR src upd mem r0 j) iLs).val = 0 ∧ (loopR src upd mem r0 j) 1 = r0 1 ∧
      (loopR src upd mem r0 j) 2 = r0 2 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [loopM_zero]
    exact ⟨DetExec.refl _ _, hph, hi, hs, rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hex, h1, h2, h3, h4, h5⟩ := ih (by omega)
    have hslot := slot_det src dst m gF upd exitF N O ph hst hupd hw _ (loopM src dst gF mem (r0 1) (r0 2) j) j
      h1 h2 (by omega) h3 hm
    have e0 := loopM_src src dst m gF hd mem (r0 1) (r0 2) j (by omega) 0 (by norm_num)
    have e1 := loopM_src src dst m gF hd mem (r0 1) (r0 2) j (by omega) 1 (by norm_num)
    have e2 := loopM_src src dst m gF hd mem (r0 1) (r0 2) j (by omega) 2 (by norm_num)
    simp only [Nat.add_zero] at e0
    simp only [e0, e1, e2, h4, h5] at hslot
    rw [← loopM_succ] at hslot
    obtain ⟨c1, c2, c3, c4, c5⟩ := nxtS_val (r := upd (r5 (loopR src upd mem r0 j) (mem (src + 3 * j))
      (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)))) (i := j + 1) (by omega)
    obtain ⟨b1, b2, b3, -, -, -, -⟩ := r5_val (loopR src upd mem r0 j) (mem (src + 3 * j))
      (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2))
    obtain ⟨u1, u2, u3⟩ := hupd (r5 (loopR src upd mem r0 j) (mem (src + 3 * j))
      (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)))
    refine ⟨(hex.trans hslot).cast ?_ (by ring), ?_, c1, c2, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append]; simp
    · show ((loopR src upd mem r0 (j + 1)) iPh).val = ph
      simp only [loopR]; rw [c3, u1, b1, h1]
    · simp only [loopR]; rw [c4, u2, b2, h4]
    · simp only [loopR]; rw [c5, u3, b3, h5]
end loop
end WrapC
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem gate_apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem gate_apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
def renGate (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) : Gate W where
  k := g.k
  addr := fun i => f (g.addr i)
  addr_inj := hf.comp g.addr_inj
  m := g.m
  m_pos := g.m_pos
  f := g.f
def renC (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) : Circuit W :=
  c.map fun g => renGate g f hf
def tapeRen (f : ℕ → ℕ) (hf : Function.Injective f) : (c : Circuit W) → Circuit.Tape (renC c f hf) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeRen f hf c)
theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]
theorem renC_length (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).length = c.length := by simp [renC]
theorem renC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxArity K := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_det {c : Circuit W} (h : c.Deterministic) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).Deterministic := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renGate_apply_img (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) (mem : ℕ → W)
    (ρ : Fin g.m) (b : ℕ) : (renGate g f hf).apply mem ρ (f b) = g.apply (fun b => mem (f b)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := gate_apply_addr (renGate g f hf) mem ρ i
    have e2 := gate_apply_addr g (fun b => mem (f b)) ρ i
    exact e1.trans e2.symm
  · rw [gate_apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply gate_apply_of_not_mem
    intro i hi; exact h ⟨i, hf hi⟩
theorem run_renC_img (f : ℕ → ℕ) (hf : Function.Injective f) : ∀ (c : Circuit W)
    (t : (renC c f hf).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (renC c f hf) t mem (f b)) = Circuit.run c (tapeRen f hf c t) (fun b => mem (f b))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (renC c f hf) t ((renGate g f hf).apply mem ρ) (f b)) =
        Circuit.run c (tapeRen f hf c t) (g.apply (fun b => mem (f b)) ρ)
      rw [run_renC_img f hf c t]
      congr 1; funext b; exact renGate_apply_img g f hf mem ρ b
theorem run_untouched : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ),
    (∀ g ∈ c, ∀ i, g.addr i ≠ a) → Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      rw [run_untouched c t _ a (fun g' hg' => ha g' (by simp [hg'])),
        gate_apply_of_not_mem g mem ρ a (ha g (by simp))]
theorem run_local (B : Set ℕ) : ∀ (c : Circuit W), (∀ g ∈ c, ∀ i, g.addr i ∈ B) →
    ∀ (t : c.Tape) (m1 m2 : ℕ → W), (∀ a ∈ B, m1 a = m2 a) →
      ∀ a ∈ B, Circuit.run c t m1 a = Circuit.run c t m2 a
  | [], _, _, _, _, h => h
  | g :: c, hB, t, m1, m2, h => by
      obtain ⟨ρ, t⟩ := t
      show ∀ a ∈ B, Circuit.run c t (g.apply m1 ρ) a = Circuit.run c t (g.apply m2 ρ) a
      apply run_local B c (fun g' hg' => hB g' (by simp [hg']))
      intro a ha
      by_cases hx : ∃ i, g.addr i = a
      · obtain ⟨i, rfl⟩ := hx
        rw [gate_apply_addr, gate_apply_addr]
        congr 1; funext j; exact h _ (hB g (by simp) j)
      · rw [gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩),
          gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩)]
        exact h a ha
def addrs (c : Circuit W) : Finset ℕ := (c.flatMap fun g => List.ofFn g.addr).toFinset
theorem mem_addrs {c : Circuit W} {g : Gate W} (hg : g ∈ c) (i : Fin g.k) : g.addr i ∈ addrs c := by
  simp only [addrs, List.mem_toFinset, List.mem_flatMap, List.mem_ofFn]
  exact ⟨g, hg, i, rfl⟩
theorem card_addrs_le (c : Circuit W) : (addrs c).card ≤ c.cost := by
  unfold addrs
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  simp [Circuit.cost, Function.comp_def]
def cmpMap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  if a < m then a else if a ∈ A then m + (A.filter fun b => m ≤ b ∧ b < a).card else m + A.card + a
theorem rank_lt (m : ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.filter fun b => m ≤ b ∧ b < a).card < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
    have := h ha; simp at this⟩
theorem rank_strict (m : ℕ) (A : Finset ℕ) (a a' : ℕ) (ha : a ∈ A) (hm : m ≤ a) (h : a < a') :
    (A.filter fun b => m ≤ b ∧ b < a).card < (A.filter fun b => m ≤ b ∧ b < a').card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩
  · have : a ∈ A.filter fun b => m ≤ b ∧ b < a := hsub (by simp [ha, hm, h])
    simp at this
theorem cmpMap_inj (m : ℕ) (A : Finset ℕ) : Function.Injective (cmpMap m A) := by
  have key : ∀ a a', a < a' → cmpMap m A a ≠ cmpMap m A a' := by
    intro a a' h
    have r1 : a ∈ A → (A.filter fun b => m ≤ b ∧ b < a).card < A.card := rank_lt m A a
    have r2 : a' ∈ A → (A.filter fun b => m ≤ b ∧ b < a').card < A.card := rank_lt m A a'
    have r3 : a ∈ A → m ≤ a → (A.filter fun b => m ≤ b ∧ b < a).card <
        (A.filter fun b => m ≤ b ∧ b < a').card := fun h3 hm => rank_strict m A a a' h3 hm h
    unfold cmpMap
    by_cases h1 : a < m <;> by_cases h2 : a' < m <;> by_cases h3 : a ∈ A <;> by_cases h4 : a' ∈ A <;>
      simp only [h1, h2, h3, h4, if_true, if_false, true_implies, false_implies, not_lt] at r1 r2 r3 ⊢ <;>
      omega
  intro a a' h
  rcases lt_trichotomy a a' with h' | h' | h'
  · exact absurd h (key a a' h')
  · exact h'
  · exact absurd h.symm (key a' a h')
def cmpC (c : Circuit W) (m : ℕ) : Circuit W := renC c (cmpMap m (addrs c)) (cmpMap_inj m _)
theorem cmpC_cost (c : Circuit W) (m : ℕ) : (cmpC c m).cost = c.cost := renC_cost _ _ _
theorem cmpC_length (c : Circuit W) (m : ℕ) : (cmpC c m).length = c.length := renC_length _ _ _
theorem cmpC_addr_lt (c : Circuit W) (m : ℕ) : ∀ g ∈ cmpC c m, ∀ i, g.addr i < m + c.cost := by
  intro g hg i
  simp only [cmpC, renC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  show cmpMap m (addrs c) (g'.addr i) < _
  unfold cmpMap
  have hA := mem_addrs hg' i
  have := card_addrs_le c
  split_ifs with h
  · omega
  · have := rank_lt m _ _ hA; omega
theorem cmpC_spec (c : Circuit W) (m : ℕ) (z : W) (t : (cmpC c m).Tape) (mem : ℕ → W)
    (hz : ∀ a, m ≤ a → a < m + c.cost → mem a = z) (a : ℕ) (ha : a < m) :
    Circuit.run (cmpC c m) t mem a =
      Circuit.run c (tapeRen _ _ c t) (fun b => if b < m then mem b else z) a := by
  have h1 := congrFun (run_renC_img (cmpMap m (addrs c)) (cmpMap_inj m _) c t mem) a
  have hfa : cmpMap m (addrs c) a = a := by simp [cmpMap, ha]
  simp only [hfa] at h1
  refine h1.trans ?_
  apply run_local ({b | b < m} ∪ ↑(addrs c)) c (fun g hg i => Or.inr (mem_addrs hg i))
  · intro b hb
    by_cases hbm : b < m
    · simp [cmpMap, hbm]
    · have hbA : b ∈ addrs c := by
        rcases hb with hb | hb
        · exact absurd hb hbm
        · exact hb
      rw [if_neg hbm]
      apply hz
      · simp [cmpMap, hbm, hbA]
      · simp only [cmpMap, if_neg hbm, if_pos hbA]
        have := rank_lt m _ _ hbA; have := card_addrs_le c; omega
  · exact Or.inl ha
end PerfORAM.Circ
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := fun _ => a
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ _ => v
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) :
    (setGate a v).apply mem ρ = Function.update mem a v := by
  funext b
  by_cases h : b = a
  · subst h; rw [Function.update_self]
    exact gate_apply_addr (setGate b v) mem ρ ⟨0, Nat.one_pos⟩
  · rw [Function.update_of_ne h]
    exact gate_apply_of_not_mem _ _ _ _ (fun _ h' => h h'.symm)
def fillC (lo len : ℕ) (z : W) : Circuit W := (List.range len).map fun i => setGate (lo + i) z
theorem fillC_cost (lo len : ℕ) (z : W) : (fillC lo len z).cost = len := by
  simp [fillC, Circuit.cost, setGate, Function.comp_def]
theorem fillC_det (lo len : ℕ) (z : W) : (fillC lo len z).Deterministic := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
theorem fillC_arity (lo len : ℕ) (z : W) : (fillC lo len z).MaxArity 1 := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl
theorem fillC_addr (lo len : ℕ) (z : W) : ∀ g ∈ fillC lo len z, ∀ i, lo ≤ g.addr i ∧ g.addr i < lo + len := by
  intro g hg i; simp only [fillC, List.mem_map, List.mem_range] at hg; obtain ⟨j, hj, rfl⟩ := hg
  simp [setGate]; omega
theorem run_fillC (lo z) : ∀ (len : ℕ) (t : (fillC lo len z).Tape) (mem : ℕ → W),
    Circuit.run (fillC lo len z) t mem = fun a => if lo ≤ a ∧ a < lo + len then z else mem a := by
  intro len
  induction len with
  | zero => intro t mem; funext a; simp only [fillC, List.range_zero, List.map_nil]; rw [if_neg (by omega)]; rfl
  | succ len ih =>
    intro t mem
    have hsplit : fillC lo (len + 1) z = fillC lo len z ++ [setGate (lo + len) z] := by
      simp [fillC, List.range_succ]
    revert t; rw [hsplit]; intro t
    rw [run_append, ih]
    obtain ⟨ρ, u⟩ := (tapeAppend (fillC lo len z) [setGate (lo + len) z] t).2
    show (setGate (lo + len) z).apply _ ρ = _
    rw [setGate_apply]
    funext a
    by_cases ha : a = lo + len
    · subst ha; rw [Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne ha]
      by_cases h : lo ≤ a ∧ a < lo + len
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
end PerfORAM.Circ
namespace PerfORAM
open OblivCircuit Circ
def writeRecs {w s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) : ℕ → Word w :=
  fun a => if h : S ≤ a ∧ a < S + s * n then
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    y ⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩ ⟨(a - S) % s, Nat.mod_lt _ hs⟩
  else mem a
end PerfORAM
namespace PerfORAM
open OblivCircuit Circ
instance tapeNe {W : Type} : (c : Circuit W) → Nonempty c.Tape
  | [] => ⟨PUnit.unit⟩
  | g :: c => ⟨(⟨0, g.m_pos⟩, (tapeNe c).some)⟩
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
theorem readRecs_view_load {w s n S : ℕ} (hs : 0 < s) (mem : ℕ → Word w) :
    (fun b => if b < s * n then mem (b + S) else Word.zero w) = loadRecs (readRecs w s n S mem) := by
  funext b
  unfold loadRecs readRecs
  by_cases hb : b < s * n
  · rw [if_pos hb, dif_pos hb]
    congr 1
    have := Nat.div_add_mod b s
    simp only; omega
  · rw [if_neg hb, dif_neg hb]
end PerfORAM
end
section
namespace OptShuffleAux
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM
theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card
theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb
theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w
theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]
theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp
theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)
theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _
theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))
theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring
theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)
theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))
theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]
theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩
theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩
theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩
theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega
theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)
theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]
theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega
theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)
theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring
theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)
theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg
theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]
theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]
theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2
theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring
theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]
theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1
theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2
theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring
theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]
theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def firstBlock (n₀ n₁ : ℕ) : Fin (n₀ + n₁) → Bool := fun i => decide ((i : ℕ) < n₀)
theorem blockPerm_castAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (i : Fin n₀) : OptShuffle.blockPerm π₀ π₁ (Fin.castAdd n₁ i) = Fin.castAdd n₁ (π₀ i) := by
  simp [OptShuffle.blockPerm]
theorem blockPerm_natAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (j : Fin n₁) : OptShuffle.blockPerm π₀ π₁ (Fin.natAdd n₀ j) = Fin.natAdd n₀ (π₁ j) := by
  simp [OptShuffle.blockPerm]
def bP {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) : Equiv.Perm (Fin (n₀ + n₁)) :=
  OptShuffle.blockPerm p.1 p.2
theorem bP_pres {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) :
    firstBlock n₀ n₁ ∘ bP p = firstBlock n₀ n₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp, bP, blockPerm_castAdd, firstBlock, Fin.coe_castAdd]
    simp
  · simp only [Function.comp, bP, blockPerm_natAdd, firstBlock, Fin.coe_natAdd]
    simp
theorem bP_inj {n₀ n₁ : ℕ} : Function.Injective (bP (n₀ := n₀) (n₁ := n₁)) := by
  rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ h
  simp only [bP] at h
  have h0 : π₀ = π₀' := by
    ext i
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.castAdd n₁ i) : ℕ)) h
    simpa [blockPerm_castAdd] using this
  have h1 : π₁ = π₁' := by
    ext j
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.natAdd n₀ j) : ℕ)) h
    simpa [blockPerm_natAdd] using this
  rw [h0, h1]
theorem bP_surj {n₀ n₁ : ℕ} (ρ : Equiv.Perm (Fin (n₀ + n₁)))
    (hρ : firstBlock n₀ n₁ ∘ ρ = firstBlock n₀ n₁) : ∃ p, bP p = ρ := by
  have hm : ∀ k, ((ρ k : ℕ) < n₀ ↔ (k : ℕ) < n₀) := by
    intro k
    have := congrFun hρ k
    simp only [Function.comp, firstBlock] at this
    simpa using this
  let f₀ : Fin n₀ → Fin n₀ := fun i => ⟨ρ (Fin.castAdd n₁ i), (hm _).2 (by simp)⟩
  let f₁ : Fin n₁ → Fin n₁ := fun j => ⟨ρ (Fin.natAdd n₀ j) - n₀, by
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have := (ρ (Fin.natAdd n₀ j)).2
    omega⟩
  have hf₀ : Function.Injective f₀ := by
    intro a b h
    have : ρ (Fin.castAdd n₁ a) = ρ (Fin.castAdd n₁ b) := Fin.ext (by simpa [f₀] using h)
    have := ρ.injective this
    exact Fin.castAdd_injective _ _ this
  have hf₁ : Function.Injective f₁ := by
    intro a b h
    have ha : ¬ ((ρ (Fin.natAdd n₀ a) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have hb : ¬ ((ρ (Fin.natAdd n₀ b) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have h' : (ρ (Fin.natAdd n₀ a) : ℕ) = ρ (Fin.natAdd n₀ b) := by
      simp only [f₁, Fin.mk.injEq] at h; omega
    have := ρ.injective (Fin.ext h')
    exact Fin.natAdd_injective _ _ this
  let π₀ := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.1 hf₀)
  let π₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.1 hf₁)
  refine ⟨(π₀, π₁), ?_⟩
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [bP, blockPerm_castAdd, Fin.coe_castAdd]
    rfl
  · simp only [bP, blockPerm_natAdd, Fin.coe_natAdd]
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    show n₀ + ((ρ (Fin.natAdd n₀ j) : ℕ) - n₀) = _
    omega
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
def DistStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A)))
theorem loadRecs_header {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i : Fin n) :
    loadRecs x (s * i) = header hs (x i) := by
  have h : s * i < s * n := Nat.mul_lt_mul_of_pos_left i.2 hs
  unfold loadRecs header
  rw [dif_pos h]
  have e1 : (⟨s * i / s, by rw [Nat.mul_div_cancel_left _ hs]; exact i.2⟩ : Fin n)
      = i := Fin.ext (by simp [Nat.mul_div_cancel_left _ hs])
  have e2 : (⟨s * i % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext (by simp)
  dsimp only
  rw [e1, e2]
theorem loadRecs_high {w s n : ℕ} (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]
theorem maxArity_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxArity K) (hKL : K ≤ L) :
    c.MaxArity L := fun g hg => (h g hg).trans hKL
theorem maxSample_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxSample K) (hKL : K ≤ L) :
    c.MaxSample L := fun g hg => (h g hg).trans hKL
section RD
variable (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s)
abbrev rdC1 : Circuit (Word w) := cntC w s (s * n + n) mark hs n 0 (by simp)
abbrev rdC2 : Circuit (Word w) := sampC w (s * n + n) (s * n) n 0 (by omega)
abbrev rdC3 : Circuit (Word w) := [zeroGate w (s * n + n)]
abbrev rdPre : Circuit (Word w) := rdC1 w s n mark hs ++ (rdC2 w s n ++ rdC3 w s n)
def rdProj (t : (rdPre w s n mark hs).Tape) : (rdC2 w s n).Tape :=
  (tapeAppend (rdC2 w s n) (rdC3 w s n)
    (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2).1
def rdA (t : (rdPre w s n mark hs).Tape) (r : ℕ) : Fin n → Bool :=
  samp w (s * n + n) (s * n) n 0 (by omega) (rdProj w s n mark hs t) r
theorem run_rdPre (hn : n < 2 ^ w) (x : Fin n → Rec w s) (t : (rdPre w s n mark hs).Tape) :
    Circuit.run (rdPre w s n mark hs) t (loadRecs x) =
      loadRecsBits x (rdA w s n mark hs t (cnt fun i => mark (header hs (x i)))) := by
  set r := cnt fun i => mark (header hs (x i)) with hr
  have hrn : r ≤ n := cnt_le _
  unfold rdPre
  rw [run_append, run_append]
  set t1 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).1
  set t23 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2
  set t2 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).1
  set t3 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).2
  have hC0 : (loadRecs x (s * n + n)).val = 0 := by
    rw [loadRecs_high x _ (by omega)]; rfl
  have h1 : ∀ a, Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x) a =
      if a = s * n + n then wnat w r else loadRecs x a := by
    intro a
    unfold rdC1
    rw [run_cntC w s _ mark hs n 0 _ t1 _ (by rw [hC0]; omega) a]
    split_ifs
    · congr 1
      rw [hC0, zero_add, hr, cnt_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, loadRecs_header hs x i]
    · rfl
  set mem1 := Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x)
  have hmem1C : mem1 (s * n + n) = wnat w r := by rw [h1]; simp
  funext a
  show (zeroGate w (s * n + n)).apply (Circuit.run (rdC2 w s n) t2 mem1) t3.1 a = _
  rw [zeroGate_apply]
  unfold loadRecsBits
  by_cases haC : a = s * n + n
  · rw [if_pos haC, dif_neg (by omega), loadRecs_high x _ (by omega)]
  rw [if_neg haC]
  by_cases hab : s * n ≤ a ∧ a < s * n + n
  · rw [dif_pos hab]
    obtain ⟨i, rfl⟩ : ∃ i, a = s * n + 0 + i := ⟨a - s * n, by omega⟩
    have := run_sampC_bits w (s * n + n) (s * n) n 0 (by omega) t2 mem1 r (by omega) hmem1C
      ⟨i, by omega⟩
    simp only at this
    rw [this]
    unfold bitw rdA rdProj
    simp only [add_zero, Nat.add_sub_cancel_left]
    rfl
  · rw [dif_neg hab]
    rw [show Circuit.run (rdC2 w s n) t2 mem1 a = mem1 a from
      run_sampC_frame w (s * n + n) (s * n) n 0 (by omega) t2 mem1 a haC (by omega)]
    rw [h1, if_neg haC]
end RD
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem divmod {d q r : ℕ} (hr : r < d) : (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by ring, hr⟩
theorem loadRecs_apply {w s n : ℕ} (x : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    loadRecs x (s * i + j) = x i j := by
  have hs : 0 < s := by have := j.2; omega
  have h : s * i + j < s * n := by
    have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
    have := j.2; rw [Nat.mul_add] at *; omega
  obtain ⟨h1, h2⟩ := divmod (q := (i : ℕ)) j.2
  unfold loadRecs
  rw [dif_pos h]
  dsimp only
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2
theorem mul_lt_of {s i n j : ℕ} (hi : i < n) (hj : j < s) : s * i + j < s * n := by
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add] at this; omega
def expandPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).reverse.map fun a => ⟨(a, a + a / s + 1), by show a ≠ a + a / s + 1; generalize a / s = q; omega⟩
def compressPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).map fun a => ⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩
theorem expandPairs_safe (s n : ℕ) : Safe (expandPairs s n) := by
  unfold Safe expandPairs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : a / s ≤ b / s := Nat.div_le_div_right hab.le
  show (b + b / s + 1 ≠ a + a / s + 1) ∧ (b + b / s + 1 ≠ a)
  generalize a / s = qa at *
  generalize b / s = qb at *
  constructor <;> omega
theorem compressPairs_safe (s n : ℕ) : Safe (compressPairs s n) := by
  unfold Safe compressPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  show (a ≠ b) ∧ (a ≠ b + b / s + 1)
  generalize b / s = qb
  constructor <;> omega
theorem expandPairs_length (s n : ℕ) : (expandPairs s n).length = s * n := by
  simp [expandPairs]
theorem compressPairs_length (s n : ℕ) : (compressPairs s n).length = s * n := by
  simp [compressPairs]
def tagPairs {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) : List (ℕ × Word w) :=
  (List.range n).map fun i => ((s + 1) * i, tag i)
theorem tagPairs_nodup {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) :
    (tagPairs s n tag).Pairwise fun p q => p.1 ≠ q.1 := by
  unfold tagPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : (s + 1) * a < (s + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  simp only; omega
def tagged {w s n : ℕ} (x : Fin n → Rec w s) (tag : ℕ → Word w) : Fin n → Rec w (s + 1) :=
  fun i => Fin.cons (tag i) (x i)
abbrev expandC (w s n : ℕ) (tag : ℕ → Word w) : Circuit (Word w) :=
  copyC (expandPairs s n) ++ setC (tagPairs s n tag)
theorem expandC_cost (w s n : ℕ) (tag : ℕ → Word w) :
    (expandC w s n tag).cost = 2 * (s * n) + n := by
  rw [expandC, cost_append, copyC_cost, setC_cost, expandPairs_length]
  simp [tagPairs]
theorem expandC_arity (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).MaxArity 2 :=
  maxArity_append (copyC_arity _) (maxArity_mono (setC_arity _) (by norm_num))
theorem expandC_det (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [copyC_det _ g h, setC_det _ g h]
theorem run_expandC {w s n : ℕ} (hs : 0 < s) (tag : ℕ → Word w) (x : Fin n → Rec w s)
    (t : (expandC w s n tag).Tape) :
    Circuit.run (expandC w s n tag) t (loadRecs x) = loadRecs (tagged x tag) := by
  unfold expandC
  rw [run_append]
  set t1 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).1
  set t2 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).2
  set M1 := Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)
  funext a
  by_cases hlt : a < (s + 1) * n
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < s + 1 ∧ a = (s + 1) * i + j :=
      ⟨a / (s + 1), a % (s + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod a (s + 1)).symm⟩
    have hi : i < n := by
      by_contra h
      have : (s + 1) * n ≤ (s + 1) * i := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases j with _ | j'
    ·
      have hmem : ((s + 1) * i, tag i) ∈ tagPairs s n tag := by
        simp only [tagPairs, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
      have h1 := run_setC_mem _ (tagPairs_nodup s n tag) t2
        (Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)) _ hmem
      have h2 : loadRecs (tagged x tag) ((s + 1) * i) = tag i := by
        have := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨0, by omega⟩
        simpa [tagged] using this
      simp only [add_zero]
      rw [h2]
      exact h1
    ·
      have hj' : j' < s := by omega
      have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ (s + 1) * i + (j' + 1) := by
        intro p hp
        simp only [tagPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i', _, rfl⟩ := hp
        have h1 := (divmod (d := s + 1) (q := i') (r := 0) (by omega)).2
        have h2 := (divmod (d := s + 1) (q := i) (r := j' + 1) (by omega)).2
        intro h
        simp only at h
        rw [add_zero, h] at h1
        omega
      rw [run_setC_other _ t2 _ _ hnot]
      have hb : s * i + j' < s * n := mul_lt_of hi hj'
      have hbs : (s * i + j') / s = i := (divmod (d := s) (q := i) (r := j') hj').1
      have hmem : (⟨(s * i + j', s * i + j' + (s * i + j') / s + 1),
          by show s * i + j' ≠ s * i + j' + (s * i + j') / s + 1; generalize (s * i + j') / s = q; omega⟩ : CP)
            ∈ expandPairs s n := by
        simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨s * i + j', hb, rfl⟩
      have h1 := run_copyC_dst _ (expandPairs_safe s n) t1 (loadRecs x) _ hmem
      simp only at h1
      rw [hbs] at h1
      rw [show (s + 1) * i + (j' + 1) = s * i + j' + i + 1 by ring]
      refine Eq.trans h1 ?_
      have h2 := loadRecs_apply x ⟨i, hi⟩ ⟨j', hj'⟩
      have h3 := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨j' + 1, hj⟩
      simp only at h2 h3
      rw [h2, show s * i + j' + i + 1 = (s + 1) * i + (j' + 1) by ring, h3]
      simp only [tagged]
      rw [show (⟨j' + 1, hj⟩ : Fin (s + 1)) = Fin.succ ⟨j', hj'⟩ from rfl, Fin.cons_succ]
  ·
    have hz : loadRecs (tagged x tag) a = Word.zero w := loadRecs_high _ _ (by omega)
    rw [hz]
    have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ a := by
      intro p hp
      simp only [tagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i', hi', rfl⟩ := hp
      have : (s + 1) * (i' + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hi'
      simp only; rw [Nat.mul_add] at this; omega
    rw [run_setC_other _ t2 M1 a hnot]
    have hnot2 : ∀ p ∈ expandPairs s n, p.1.2 ≠ a := by
      intro p hp
      simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      have hbs : b / s < n := by
        rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.mul_comm]; exact hb
      have : b % s < s := Nat.mod_lt _ hs
      have e := Nat.div_add_mod b s
      have : (s + 1) * (b / s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hbs
      intro h
      rw [Nat.mul_add] at this
      have e2 : (s + 1) * (b / s) = s * (b / s) + b / s := by ring
      omega
    show Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x) a = _
    rw [run_copyC_other _ t1 _ a hnot2]
    exact loadRecs_high _ _ (by nlinarith)
abbrev compressC (w s n : ℕ) : Circuit (Word w) := copyC (compressPairs s n)
theorem compressC_cost (w s n : ℕ) : (compressC w s n).cost = 2 * (s * n) := by
  rw [compressC, copyC_cost, compressPairs_length]
theorem readRecs_compressC {w s n : ℕ} (hs : 0 < s) (t : (compressC w s n).Tape)
    (M : ℕ → Word w) :
    readRecs w s n 0 (Circuit.run (compressC w s n) t M) =
      fun i j => readRecs w (s + 1) n 0 M i j.succ := by
  funext i j
  unfold readRecs
  set a := s * i + j
  have ha : a < s * n := mul_lt_of i.2 j.2
  have has : a / s = i := (divmod (d := s) (q := i) (r := j) j.2).1
  have hmem : (⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩ : CP) ∈ compressPairs s n := by
    simp only [compressPairs, List.mem_map, List.mem_range]
    exact ⟨a, ha, rfl⟩
  have := run_copyC_dst _ (compressPairs_safe s n) t M _ hmem
  simp only at this
  rw [zero_add, this, has, zero_add, Fin.val_succ]
  congr 1
  simp only [a]; ring
end OptShuffleAux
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
theorem readRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) :
    readRecs w s n S (writeRecs mem S y) = y := by
  funext i j; exact writeRecs_apply_in mem S y i j
theorem readRecs_right {s n₁ n₂ : ℕ} (mem : ℕ → Word w) (S : ℕ) :
    readRecs w s n₂ (S + s * n₁) mem = fun i => readRecs w s (n₁ + n₂) S mem (Fin.natAdd n₁ i) := by
  funext i j; simp only [readRecs, Fin.natAdd]; congr 1; ring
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
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT
variable {w : ℕ}
def RelR (rW : R1 w) (ri : Regs w 990) : Prop :=
  (∀ i : Fin (1021 + 3), 993 ≤ i.val → rW i = Word.zero w) ∧
    ∀ i : Fin (1021 + 3), (h : i.val < 993) → 3 ≤ i.val → rW i = ri ⟨i.val, h⟩
theorem rd_setIn_rel {rW : R1 w} {ri : Regs w 990} (h : RelR rW ri) (x : Fin 3 → Word w) :
    rd h990 (setIn rW x) = setIn ri x := by
  funext i
  simp only [rd, setIn, Fin.val_castLE]
  split_ifs with h3
  · rfl
  · exact h.2 _ (by simp) (by simp; omega)
theorem relR_zero : RelR (fun _ => Word.zero w) (fun _ => Word.zero w) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
def InC (c r : R1 w) : Prop := ∀ i : Fin (1021 + 3), 993 ≤ i.val → r i = c i
theorem inC_ext {c r : R1 w} (h : InC c r) (ri : Regs w 990) : InC c (ext r ri) := by
  intro i hi
  simp only [ext]
  rw [dif_neg (by omega)]
  exact h i hi
theorem inC_self (c : R1 w) : InC c c := fun _ _ => rfl
def padS (P : WP w) (r : R1 w) (j : ℕ) : R1 w :=
  Function.update (Function.update (startR P r) iPc (wv w j)) iPd (wv w (j / 2 ^ w))
def padEnd (P : WP w) (r : R1 w) : R1 w := afterPad (padS P r 0)
theorem wv_mod (a : ℕ) : (wv w a).val = a % 2 ^ w := rfl
section pre
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w)
theorem padS_ph (r : R1 w) (j : ℕ) : padS P r j iPh = wv w 1 := by
  simp [padS, startR, iPh, iPc, iKd, iPd]
theorem padS_pc (r : R1 w) (j : ℕ) : padS P r j iPc = wv w j := by
  simp [padS, iPc, iPd]
theorem padS_pd (r : R1 w) (j : ℕ) : padS P r j iPd = wv w (j / 2 ^ w) := by
  simp [padS]
include hw in
theorem padS_step (r : R1 w) (j : ℕ) (hj : j + 1 < 2 ^ w * 2 ^ w) :
    (W P M).step (padS P r (j + 1)) = .sample 1 Nat.one_pos (fun _ => padS P r j) := by
  have hp : (2 : ℕ) ^ w > 0 := Nat.two_pow_pos w
  have hq : (j + 1) / 2 ^ w < 2 ^ w := Nat.div_lt_of_lt_mul hj
  have hq' : j / 2 ^ w < 2 ^ w := lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hq
  have h1 : ((padS P r (j + 1)) iPh).val = 1 := by rw [padS_ph, wv_val (lt_pw hw (by norm_num))]
  by_cases hc : (j + 1) % 2 ^ w = 0
  · have hd : (j + 1) / 2 ^ w ≠ 0 := by
      intro h0
      have := Nat.div_add_mod (j + 1) (2 ^ w)
      rw [h0, hc] at this; omega
    have e1 : ((padS P r (j + 1)) iPc).val = 0 := by rw [padS_pc, wv_mod, hc]
    have e2 : ((padS P r (j + 1)) iPd).val ≠ 0 := by rw [padS_pd, wv_val hq]; exact hd
    rw [sel_padHi P M _ h1 e1 e2]
    congr 2; funext _
    have hjm : j % 2 ^ w = 2 ^ w - 1 := by
      have := Nat.div_add_mod (j + 1) (2 ^ w); have := Nat.div_add_mod j (2 ^ w)
      have := Nat.mod_lt j hp
      rcases Nat.lt_or_ge (j % 2 ^ w) (2 ^ w - 1) with h | h
      · exfalso
        have e : (j + 1) % 2 ^ w = j % 2 ^ w + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · omega
    have hjd : j / 2 ^ w = (j + 1) / 2 ^ w - 1 := by
      have a1 := Nat.div_add_mod (j + 1) (2 ^ w); have a2 := Nat.div_add_mod j (2 ^ w)
      rw [hc] at a1; rw [hjm] at a2
      have e : 2 ^ w * ((j + 1) / 2 ^ w) = 2 ^ w * (j / 2 ^ w + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have e2 := Nat.eq_of_mul_eq_mul_left hp e
      rw [e2, Nat.add_sub_cancel]
    funext i
    simp only [padHi, padS, Function.update_apply]
    by_cases h3 : i = iPc
    · subst h3; simp [iPd, iPc]; apply Fin.ext; rw [wv_mod, wv_mod, hjm, Nat.mod_eq_of_lt (by omega)]
    · by_cases h4 : i = iPd
      · subst h4; simp [iPd, iPc]; rw [wv_val hq, hjd]
      · simp [h3, h4]
  · have e1 : ((padS P r (j + 1)) iPc).val ≠ 0 := by rw [padS_pc, wv_mod]; exact hc
    rw [sel_pad P M _ h1 e1]
    congr 2; funext _
    have hjm : (j + 1) % 2 ^ w = j % 2 ^ w + 1 := by
      have := Nat.mod_lt j hp
      rcases Nat.lt_or_ge (j % 2 ^ w + 1) (2 ^ w) with h | h
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact Nat.mod_eq_of_lt h
      · exfalso; apply hc
        have : j % 2 ^ w = 2 ^ w - 1 := by omega
        rw [Nat.add_mod, this, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.sub_add_cancel (by omega),
          Nat.mod_self]
    have hjd : (j + 1) / 2 ^ w = j / 2 ^ w := by
      have := Nat.div_add_mod (j + 1) (2 ^ w); have := Nat.div_add_mod j (2 ^ w)
      have e : 2 ^ w * ((j + 1) / 2 ^ w) = 2 ^ w * (j / 2 ^ w) := by omega
      exact Nat.eq_of_mul_eq_mul_left hp e
    funext i
    simp only [padS, Function.update_apply]
    by_cases h3 : i = iPc
    · subst h3; simp [iPd, iPc]; apply Fin.ext; rw [wv_mod, wv_mod, wv_mod, hjm]
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.mod_lt _ hp)]
    · by_cases h4 : i = iPd
      · subst h4; simp [iPd, iPc, hjd]
      · simp [h3, h4]
include hw in
theorem pad_det (r : R1 w) (mem : Mem w) : ∀ j, j < 2 ^ w * 2 ^ w →
    DetExec (W P M) O (padS P r j) mem (padEnd P r) mem [] (j + 1)
  | 0, _ => by
    have hs := sel_pad0 P M (padS P r 0) (by rw [padS_ph, wv_val (lt_pw hw (by norm_num))])
      (by rw [padS_pc, wv_val (lt_pw hw (by norm_num))])
      (by rw [padS_pd, Nat.zero_div, wv_val (lt_pw hw (by norm_num))])
    exact DetExec.skip hs (DetExec.refl _ _)
  | j + 1, hj => by
    have hs := padS_step P M hw r j hj
    exact (DetExec.skip hs (pad_det r mem j (by omega))).cast rfl (by omega)
include hw in
theorem pre_det (r : R1 w) (mem : Mem w) (h0 : (r iPh).val = 0) (h2 : r 2 ≠ wv w 4)
    (hp : padOf P (kOf r) < 2 ^ w * 2 ^ w) :
    DetExec (W P M) O r mem (padEnd P r) mem [] (padOf P (kOf r) + 2) := by
  have hs := sel_start P M r h0 h2
  have e : startR P r = padS P r (padOf P (kOf r)) := by
    unfold padS
    funext i
    simp only [Function.update_apply]
    by_cases h3 : i = iPd
    · subst h3; simp [startR]
    · by_cases h4 : i = iPc
      · subst h4; simp [startR, iPc, iPd, iKd]
      · simp [h3, h4]
  rw [e] at hs
  exact (DetExec.skip hs (pad_det P M O hw r mem _ hp)).cast rfl (by omega)
end pre
theorem kOf_le (r : R1 w) : kOf r ≤ 2 := by unfold kOf; split_ifs <;> omega
theorem padEnd_apply (P : WP w) (r : R1 w) (i : Fin (1021 + 3)) (h1 : i ≠ iPh) (h2 : i ≠ iPc)
    (h3 : i ≠ iKd) (h4 : i ≠ iPd) : padEnd P r i = r i := by
  unfold padEnd afterPad
  split_ifs <;> simp [Function.update_apply, padS, startR, h1, h2, h3, h4]
theorem padEnd_kd (P : WP w) (r : R1 w) : padEnd P r iKd = wv w (kOf r) := by
  unfold padEnd afterPad
  split_ifs <;> simp [Function.update_apply, padS, startR, iPh, iKd, iPc, iPd]
theorem padEnd_ph (hw : 3 ≤ w) (P : WP w) (r : R1 w) :
    (padEnd P r iPh).val = if kOf r = 1 then 4 else 2 := by
  have hk : (padS P r 0 iKd).val = kOf r := by
    simp only [padS, startR, Function.update_apply]
    simp only [iKd, iPc, iPh, iPd, if_true, show (⟨995, by norm_num⟩ : Fin (1021 + 3)) ≠ ⟨994, by norm_num⟩ by decide,
      show (⟨995, by norm_num⟩ : Fin (1021 + 3)) ≠ ⟨1003, by norm_num⟩ by decide, if_false]
    exact wv_val (lt_pw hw (by have := kOf_le r; omega))
  unfold padEnd afterPad
  rw [hk]
  split_ifs with h
  · simp [wv_val (lt_pw hw (show 4 < 8 by norm_num))]
  · simp [wv_val (lt_pw hw (show 2 < 8 by norm_num))]
section inner
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (G : ℕ) (rIn : R1 w)
  (hph : (rIn iPh).val = 2)
  (hpost0 : ∀ r mem, InC rIn r → ∀ g, g < G → (W P M).run O g (retF r) mem = PMF.pure none)
  (hpost1 : ∀ r mem, InC rIn r → ∀ e, (W P M).run O (G + e) (retF r) mem = (W P M).run O G (retF r) mem)
include hph hpost0 hpost1 in
theorem inner_sim (F : ℕ) (mem : Mem w) :
    (W P M).run O (F + G) rIn mem =
      (M.run O F (rd h990 rIn) (mem ∘ sh P.A P.D)).bind (contI (W P M) O G P.A P.D retF rIn mem) :=
  sim_run h990 (W P M) M O P.A P.D G retF (InC rIn) (fun r ri h => inC_ext h ri)
    (fun r h => sel_in P M r (by rw [h iPh (by simp [iPh])]; exact hph)) hpost0 hpost1 F rIn mem
    (inC_self rIn)
end inner
theorem finR_ph (r : R1 w) (x0 x1 : Word w) : (finR r x0 x1 iPh).val = 0 := by
  simp [finR, iPh, zero_val]
theorem finR_two (r : R1 w) (x0 x1 : Word w) : finR r x0 x1 2 = wv w 4 := by
  simp [finR]
theorem run_finR (P : WP w) (M : Machine w 990) (O : Oracle w) (r : R1 w) (x0 x1 : Word w)
    (mem : Mem w) (f : ℕ) :
    (W P M).run O (f + 1) (finR r x0 x1) mem = PMF.pure (some (finR r x0 x1, mem, [])) :=
  run_succ_halt _ O f _ mem (sel_halt P M _ (finR_ph r x0 x1) (finR_two r x0 x1))
theorem relR_finR (r : R1 w) (ri : Regs w 990) (x0 x1 : Word w)
    (h : ∀ i : Fin (1021 + 3), (hi : i.val < 993) → 3 ≤ i.val → r i = ri ⟨i.val, hi⟩) :
    RelR (finR r x0 x1) ri := by
  refine ⟨fun i hi => by simp [finR, hi], fun i hi h3 => ?_⟩
  simp only [finR]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact h i hi h3
theorem answer_finR (r : R1 w) (x0 x1 : Word w) : answer (finR r x0 x1) =
    if x0 = Word.ofNat w 1 then some x1 else none := by
  simp [answer, finR]
section merge
open PerfORAM.EmbedR
theorem embedStep_ne_halt (c : Circ w) (r : Rg w) (h : gateAt c (idx r) ≠ none) :
    embedStep c r ≠ .halt := by
  unfold embedStep
  rcases hg : gateAt c (idx r) with _ | g
  · exact absurd hg h
  · simp only
    split_ifs <;> simp
theorem wrapCE_eq (c : Circ w) (A : Rg w → Rg w) (r : Rg w) (h : gateAt c (idx r) ≠ none) :
    wrapCE c A r = embedStep c r := by
  unfold wrapCE
  have := embedStep_ne_halt c r h
  revert this
  cases embedStep c r <;> simp
theorem wrapCE_end (c : Circ w) (A : Rg w → Rg w) (r : Rg w) (h : gateAt c (idx r) = none) :
    wrapCE c A r = .sample 1 Nat.one_pos (fun _ => A r) := by
  unfold wrapCE embedStep; rw [h]
theorem keptPh : KeptR iPh := by
  refine ⟨?_, by decide, by decide⟩
  unfold Scratch iR iJ iPh; decide
variable (P : WP w) (M : Machine w 990) (O : Oracle w)
  (hlen : P.cM.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity P.cM 512)
  (hm : OblivCircuit.Circuit.MaxSample P.cM (2 ^ w)) (h2k : ∀ g ∈ P.cM, 2 * g.k + 2 < 2 ^ w)
def CCo (c : Circ w) : ℕ := 2 * OblivCircuit.Circuit.cost c + 2 * c.length
include hlen hk hm h2k in
theorem merge_run (r : R1 w) (mem : Mem w) (h5 : (r iPh).val = 5) (hC : Clean r) (hI : idx r = 0)
    (f : ℕ) :
    (W P M).run O (CCo P.cM + (f + 1)) r mem =
      (RunD P.cM mem).bind (fun m' =>
        ((W P M).run O f (finKeep (setIdx r P.cM.length)) m').map (prependOut (circTrace P.cM))) := by
  set Q : Rg w → Prop := fun r => (r iPh).val = 5 with hQdef
  have hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r' := by
    intro r r' hk' hq
    show (r' iPh).val = 5
    rw [hk' iPh keptPh]; exact hq
  have hM : ∀ r, Q r → gateAt P.cM (idx r) ≠ none → (W P M).step r = embedStep P.cM r := by
    intro r hq hg
    rw [sel_merge P M r hq, wrapCE_eq P.cM finKeep r hg]
  have := circuit_run P.cM (W P M) O Q hQ hM hlen hk hm h2k P.cM.length 0 r mem P.cM (by omega) rfl
    h5 hC hI (f + 1)
  unfold CCo
  rw [this]
  unfold RunD
  rw [PMF.bind_map]
  congr 1; funext t
  simp only [Function.comp_apply]
  have hQe : Q (setIdx r P.cM.length) := by
    show (setIdx r P.cM.length iPh).val = 5
    rw [setIdx_kept _ _ _ (by decide) (by decide)]; exact h5
  have hg : gateAt P.cM (idx (setIdx r P.cM.length)) = none := by
    rw [idx_setIdx _ _ hlen]; simp [gateAt]
  rw [Machine.run_succ_skip _ O f _ _ (by rw [sel_merge P M _ hQe, wrapCE_end P.cM finKeep _ hg])]
theorem mergeSt_clean : Clean (mergeSt (w := w)) := by
  intro i hi
  simp only [mergeSt]
  rw [if_neg]
  rintro rfl
  revert hi; unfold Scratch iR iJ iPh; decide
theorem mergeSt_idx : idx (mergeSt (w := w)) = 0 := by
  simp [idx, mergeSt, iGh, iG, iPh, zero_val]
theorem mergeSt_ph (hw : 3 ≤ w) : ((mergeSt (w := w)) iPh).val = 5 := by
  simp [mergeSt, wv_val (lt_pw hw (show 5 < 8 by norm_num))]
include hlen hk hm h2k in
theorem post_merge (hw : 3 ≤ w) (mem : Mem w) :
    ((W P M).run O (CCo P.cM + 2) mergeSt mem =
      (RunD P.cM mem).map (fun m' => some (finKeep (setIdx mergeSt P.cM.length), m', circTrace P.cM))) ∧
    (∀ g, g < CCo P.cM + 2 → (W P M).run O g mergeSt mem = PMF.pure none) ∧
    (∀ e, (W P M).run O (CCo P.cM + 2 + e) mergeSt mem = (W P M).run O (CCo P.cM + 2) mergeSt mem) := by
  have hr := merge_run P M O hlen hk hm h2k mergeSt mem (mergeSt_ph hw) mergeSt_clean mergeSt_idx
  have hfin : ∀ (f : ℕ) (m' : Mem w), (W P M).run O (f + 1) (finKeep (setIdx mergeSt P.cM.length)) m' =
      PMF.pure (some (finKeep (setIdx mergeSt P.cM.length), m', [])) := fun f m' => run_finR P M O _ _ _ m' f
  have e1 : ∀ e, (W P M).run O (CCo P.cM + 2 + e) mergeSt mem =
      (RunD P.cM mem).map (fun m' => some (finKeep (setIdx mergeSt P.cM.length), m', circTrace P.cM)) := by
    intro e
    rw [show CCo P.cM + 2 + e = CCo P.cM + ((e + 1) + 1) by omega, hr]
    simp only [hfin, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1; funext m'
    simp [prependOut]
  refine ⟨by simpa using e1 0, ?_, fun e => by rw [e1 e, ← e1 0]⟩
  have h1 : (W P M).run O (CCo P.cM + 1) mergeSt mem = PMF.pure none := by
    rw [show CCo P.cM + 1 = CCo P.cM + (0 + 1) by omega, hr]
    have : ∀ m' : Mem w, ((W P M).run O 0 (finKeep (setIdx mergeSt P.cM.length)) m').map
        (prependOut (circTrace P.cM)) = PMF.pure none := fun m' => by
      show (PMF.pure none).map _ = _
      rw [PMF.pure_map]; rfl
    simp only [this, PMF.bind_const]
  intro g hg
  exact run_none_le _ O _ _ _ h1 g (by omega)
end merge
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
def slotEnc (e : Elem w) (Q : List (Option (Word w))) : Fin 3 → Word w :=
  match e with
  | none => fun _ => Word.zero w
  | some (k, v) => ![if some k ∈ Q then wv w 2 else wv w 1, k, v]
def privM (A m : ℕ) (S : Fin m → Elem w) (Q : List (Option (Word w))) : Mem w := fun a =>
  if h : A ≤ a ∧ a < A + 3 * m then
    slotEnc (S ⟨(a - A) / 3, by omega⟩) Q ⟨(a - A) % 3, Nat.mod_lt _ (by norm_num)⟩
  else Word.zero w
theorem mg_mg (A D : ℕ) (b m1 m2 : Mem w) : mg A D (mg A D b m1) m2 = mg A D b m2 := by
  funext a; simp only [mg]; split_ifs <;> first | rfl | omega
theorem upd_low (r : R1 w) (j : Fin (1021 + 3)) (v : Word w) (i : Fin (1021 + 3)) (hi : i.val < 993)
    (hj : 993 ≤ j.val) : Function.update r j v i = r i :=
  Function.update_of_ne (fun e => by subst e; omega) _ _
theorem nxtS_low (r : R1 w) (k : ℕ) (i : Fin (1021 + 3)) (hi : i.val < 993) : nxtS r k i = r i := by
  unfold nxtS
  rw [upd_low _ _ _ _ hi (by decide), upd_low _ _ _ _ hi (by decide), upd_low _ _ _ _ hi (by decide),
    upd_low _ _ _ _ hi (by decide), upd_low _ _ _ _ hi (by decide)]
theorem r5_low (r : R1 w) (v0 v1 v2 : Word w) (i : Fin (1021 + 3)) (hi : i.val < 993) :
    r5 r v0 v1 v2 i = r i := by
  unfold r5
  repeat rw [upd_low _ _ _ _ hi (by decide)]
theorem loopR_low (src : ℕ) (upd : R1 w → R1 w) (hu : ∀ r i, i.val < 993 → upd r i = r i)
    (mem : Mem w) (r0 : R1 w) : ∀ j (i : Fin (1021 + 3)), i.val < 993 → loopR src upd mem r0 j i = r0 i
  | 0, _, _ => rfl
  | j + 1, i, hi => by
    simp only [loopR]
    rw [nxtS_low _ _ _ hi, hu _ _ hi, r5_low _ _ _ _ _ hi, loopR_low src upd hu mem r0 j i hi]
section copy
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w)
  (hA : 3 * P.n + 3 * P.m ≤ P.A) (hm : P.m < 2 ^ w)
include hw hA hm in
theorem copy_det (r : R1 w) (mem : Mem w) (h3 : (r iPh).val = 3) (hi : (r iLi).val = 0)
    (hs : (r iLs).val = 0) :
    DetExec (W P M) O r mem (finKeep (loopR (3 * P.n) id mem r P.m))
      (loopM (3 * P.n) P.A copyG mem (r 1) (r 2) P.m) (loopTr (3 * P.n) P.A P.m) (6 * P.m + 1) := by
  obtain ⟨hex, c1, c2, c3, -, -⟩ := loop_det (3 * P.n) P.A P.m copyG id finKeep (W P M) O 3
    (fun r h => sel_copy P M r h) (fun r => ⟨rfl, rfl, rfl⟩) hw (Or.inr (by omega)) hm r mem h3 hi hs
    P.m le_rfl
  have hs' : (W P M).step (loopR (3 * P.n) id mem r P.m) =
      .sample 1 Nat.one_pos (fun _ => finKeep (loopR (3 * P.n) id mem r P.m)) := by
    rw [sel_copy P M _ c1]; unfold slotOp; rw [if_pos c3, if_neg (by omega)]
  exact (hex.trans (DetExec.skip hs' (DetExec.refl _ _))).cast (by simp [loopTr]) (by ring)
include hw hA hm in
theorem post_copy (r : R1 w) (mem : Mem w) (h3 : (r iPh).val = 3) (hi : (r iLi).val = 0)
    (hs : (r iLs).val = 0) :
    (∀ e, (W P M).run O (6 * P.m + 2 + e) r mem = PMF.pure (some (finKeep (loopR (3 * P.n) id mem r P.m),
      loopM (3 * P.n) P.A copyG mem (r 1) (r 2) P.m, loopTr (3 * P.n) P.A P.m))) ∧
    (∀ g, g < 6 * P.m + 2 → (W P M).run O g r mem = PMF.pure none) := by
  have hd := copy_det P M O hw hA hm r mem h3 hi hs
  have hh : (W P M).step (finKeep (loopR (3 * P.n) id mem r P.m)) = .halt :=
    sel_halt P M _ (finR_ph _ _ _) (finR_two _ _ _)
  exact ⟨fun e => hd.run_eq hh _ (by omega), fun g hg => WrapC.DetExec.run_short hd g (by omega)⟩
end copy
theorem copyG_slot (b0 b1 b2 : Word w) (k fl : Word w) (j : Fin 3) :
    copyG k fl b0 b1 b2 j = slotEnc (decElem ![b0, b1, b2]) [] j := by
  unfold copyG
  by_cases h : b0 = Word.ofNat w 1
  · have h' : b0 = wv w 1 := h
    have e : decElem ![b0, b1, b2] = some (b1, b2) := by unfold decElem; rw [if_pos (show ![b0, b1, b2] 0 = Word.ofNat w 1 from h)]; rfl
    rw [if_pos h', e]
    simp [slotEnc]
  · have h' : ¬ b0 = wv w 1 := h
    have e : decElem ![b0, b1, b2] = none := by unfold decElem; rw [if_neg (show ¬ ![b0, b1, b2] 0 = Word.ofNat w 1 from h)]
    rw [if_neg h', e]
    rfl
theorem copy_mem (n m A D : ℕ) (hA : 3 * n + 3 * m ≤ A) (hD : 3 * m ≤ D) (mem0 mi : Mem w)
    (hz : ∀ a, A ≤ a → a < A + D → mem0 a = Word.zero w) (k fl : Word w) :
    loopM (3 * n) A copyG (mg A D mem0 mi) k fl m =
      mg A D (privM A m (readArrAt (3 * n) m mi) []) mi := by
  funext a
  unfold loopM
  split_ifs with h
  · have hrd : ∀ c, c < 3 → mg A D mem0 mi (3 * n + 3 * ((a - A) / 3) + c) =
        mi (3 * n + 3 * ((a - A) / 3) + c) :=
      fun c hc => by simp only [mg]; rw [if_pos (by omega)]
    have hr0 := hrd 0 (by norm_num)
    simp only [Nat.add_zero] at hr0
    rw [hr0, hrd 1 (by norm_num), hrd 2 (by norm_num)]
    have hR : mg A D (privM A m (readArrAt (3 * n) m mi) []) mi a =
        privM A m (readArrAt (3 * n) m mi) [] a := by
      simp only [mg]; rw [if_neg (by omega), if_pos (by omega)]
    rw [hR, copyG_slot]
    unfold privM; rw [dif_pos (by omega)]
    rfl
  · simp only [mg, privM]
    split_ifs with h1 h2 h3 <;> first | rfl | omega | exact hz a (by omega) (by omega)
section build
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w)
  (hA : 3 * P.n + 3 * P.m ≤ P.A) (hD : 3 * P.m ≤ P.D) (hm : P.m < 2 ^ w) (hpB : P.pB < 2 ^ w * 2 ^ w)
theorem setIn_ctl (rW : R1 w) (ri : Regs w 990) (hR : RelR rW ri) (x : Fin 3 → Word w)
    (i : Fin (1021 + 3)) (hi : 993 ≤ i.val) : setIn rW x i = Word.zero w := by
  simp only [setIn]; rw [dif_neg (by omega)]; exact hR.1 i hi
theorem padEnd_low (P : WP w) (r : R1 w) (i : Fin (1021 + 3)) (hi : i.val < 993) :
    padEnd P r i = r i :=
  padEnd_apply P r i (fun e => by subst e; simp [iPh] at hi) (fun e => by subst e; simp [iPc] at hi)
    (fun e => by subst e; simp [iKd] at hi) (fun e => by subst e; simp [iPd] at hi)
theorem rd_padEnd (P : WP w) (r : R1 w) : rd h990 (padEnd P r) = rd h990 r := by
  funext i; simp only [rd]; exact padEnd_low P r _ (by simp only [Fin.val_castLE]; omega)
theorem bind_eq_map {α β : Type} (p : PMF α) (k : α → PMF β) (F : α → β) (h : ∀ a, k a = PMF.pure (F a)) :
    p.bind k = p.map F := by
  rw [show k = PMF.pure ∘ F from funext h]; rfl
include hw hA hD hm hpB in
theorem build_run (rW : R1 w) (ri : Regs w 990) (hR : RelR rW ri) (mem0 : Mem w)
    (hz : ∀ a, P.A ≤ a → a < P.A + P.D → mem0 a = Word.zero w) (f : ℕ) :
    ∃ BR : Regs w 990 → Mem w → R1 w, (∀ x y, RelR (BR x y) x) ∧
      (W P M).run O (P.pB + 2 + (f + (6 * P.m + 2))) (setIn rW buildCmd) mem0 =
        (M.run O f (setIn ri buildCmd) (mem0 ∘ sh P.A P.D)).map (Option.map fun x =>
          (BR x.1 x.2.1, mg P.A P.D (privM P.A P.m (readArrAt (3 * P.n) P.m x.2.1) []) x.2.1,
            shT P.A P.D x.2.2 ++ loopTr (3 * P.n) P.A P.m)) := by
  set r := setIn rW buildCmd with hr
  have hc : ∀ i : Fin (1021 + 3), 993 ≤ i.val → r i = Word.zero w := setIn_ctl rW ri hR _
  have h0 : (r iPh).val = 0 := by rw [hc iPh (by decide)]; rfl
  have hr2 : r 2 = Word.zero w := rfl
  have h2 : r 2 ≠ wv w 4 := by
    rw [hr2, zero_eq_wv]; exact wv_inj hw (by norm_num) (by norm_num) (by norm_num)
  have hk : kOf r = 0 := by simp [kOf, show r 0 = Word.zero w from rfl]
  have hpad : padOf P (kOf r) = P.pB := by simp [padOf, hk]
  have hpre := pre_det P M O hw r mem0 h0 h2 (by rw [hpad]; exact hpB)
  rw [hpad] at hpre
  set rIn := padEnd P r with hrIn
  have hph : (rIn iPh).val = 2 := by rw [hrIn, padEnd_ph hw, hk]; rfl
  have hkd : (rIn iKd).val = 0 := by
    rw [hrIn, padEnd_kd, hk]; exact wv_val (lt_pw hw (by norm_num))
  have hret : ∀ r', InC rIn r' → retF r' = Function.update r' iPh (wv w 3) := by
    intro r' h'
    unfold retF; rw [if_pos (by rw [h' iKd (by decide)]; exact hkd)]
  have hlo : ∀ r', InC rIn r' → ((Function.update r' iPh (wv w 3)) iPh).val = 3 ∧
      ((Function.update r' iPh (wv w 3)) iLi).val = 0 ∧ ((Function.update r' iPh (wv w 3)) iLs).val = 0 := by
    intro r' h'
    refine ⟨by simp [wv_val (lt_pw hw (show 3 < 8 by norm_num))], ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h' iLi (by decide), hrIn,
        padEnd_apply P r iLi (by decide) (by decide) (by decide) (by decide), hc iLi (by decide)]; rfl
    · rw [Function.update_of_ne (by decide), h' iLs (by decide), hrIn,
        padEnd_apply P r iLs (by decide) (by decide) (by decide) (by decide), hc iLs (by decide)]; rfl
  have hpost0 : ∀ r' mem, InC rIn r' → ∀ g, g < 6 * P.m + 2 → (W P M).run O g (retF r') mem = PMF.pure none := by
    intro r' mem h' g hg
    obtain ⟨a1, a2, a3⟩ := hlo r' h'
    rw [hret r' h']; exact (post_copy P M O hw hA hm _ mem a1 a2 a3).2 g hg
  have hpost1 : ∀ r' mem, InC rIn r' → ∀ e, (W P M).run O (6 * P.m + 2 + e) (retF r') mem =
      (W P M).run O (6 * P.m + 2) (retF r') mem := by
    intro r' mem h' e
    obtain ⟨a1, a2, a3⟩ := hlo r' h'
    rw [hret r' h', (post_copy P M O hw hA hm _ mem a1 a2 a3).1 e, (post_copy P M O hw hA hm _ mem a1 a2 a3).1 0]
  refine ⟨fun ri' mi' => finKeep (loopR (3 * P.n) id (mg P.A P.D mem0 mi')
    (Function.update (ext rIn ri') iPh (wv w 3)) P.m), ?_, ?_⟩
  · intro ri' mi'
    apply relR_finR
    intro i hi h3
    rw [loopR_low _ id (fun _ _ _ => rfl) _ _ _ i hi, upd_low _ _ _ _ hi (by decide)]
    simp only [ext]; rw [dif_pos hi]
  rw [hpre.run_prefix, prependOut_nil, PMF.map_id, inner_sim P M O _ rIn hph hpost0 hpost1 f mem0,
    hrIn, rd_padEnd, rd_setIn_rel hR]
  apply bind_eq_map
  intro o
  rcases o with _ | ⟨ri', mi', ti⟩
  · rfl
  · simp only [contI, Option.map_some]
    obtain ⟨a1, a2, a3⟩ := hlo (ext rIn ri') (inC_ext (inC_self rIn) ri')
    rw [hret _ (inC_ext (inC_self rIn) ri'),
      show 6 * P.m + 2 = 6 * P.m + 2 + 0 from rfl, (post_copy P M O hw hA hm _ _ a1 a2 a3).1 0,
      PMF.pure_map, copy_mem P.n P.m P.A P.D hA hD mem0 mi' hz]
    rfl
end build
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM
theorem om_apply {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s = ∑' x, s.indicator p x := PMF.toOuterMeasure_apply p s
theorem om_ne_top {α : Type*} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [om_apply]; exact le_trans (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self s p x)
      (le_of_eq p.tsum_coe))
theorem om_union {α : Type*} (p : PMF α) (s t : Set α) (h : Disjoint s t) :
    p.toOuterMeasure (s ∪ t) = p.toOuterMeasure s + p.toOuterMeasure t := by
  rw [om_apply, om_apply, om_apply, ← ENNReal.tsum_add]
  congr 1; ext x
  exact congrFun (Set.indicator_union_of_disjoint h p) x
theorem om_compl {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [← om_union p s sᶜ disjoint_compl_right, Set.union_compl_self, om_apply, Set.indicator_univ,
    p.tsum_coe]
theorem bind_sub_le {α β : Type*} (p q : PMF α) (G : α → PMF β) (E : Set β) :
    ((p.bind G).toOuterMeasure E).toReal ≤ ((q.bind G).toOuterMeasure E).toReal +
      ((p.toOuterMeasure {x | q x ≤ p x}).toReal - (q.toOuterMeasure {x | q x ≤ p x}).toReal) := by
  classical
  set A : Set α := {x | q x ≤ p x}
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have hg : ∀ x, (G x).toOuterMeasure E ≤ 1 := fun x => by
    rw [om_apply]; exact le_trans (ENNReal.tsum_le_tsum fun y => Set.indicator_le_self E _ y)
      (le_of_eq (G x).tsum_coe)
  have hpt : ∀ x, p x * (G x).toOuterMeasure E + A.indicator q x ≤
      q x * (G x).toOuterMeasure E + A.indicator p x := fun x => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hx' : q x ≤ p x := hx
      calc p x * (G x).toOuterMeasure E + q x
          = (q x + (p x - q x)) * (G x).toOuterMeasure E + q x := by
            rw [add_tsub_cancel_of_le hx']
        _ = q x * (G x).toOuterMeasure E + ((p x - q x) * (G x).toOuterMeasure E + q x) := by
            rw [add_mul, add_assoc]
        _ ≤ q x * (G x).toOuterMeasure E + ((p x - q x) * 1 + q x) := by
            gcongr; exact hg x
        _ = _ := by rw [mul_one, tsub_add_cancel_of_le hx']
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero, add_zero]
      have hx' : p x < q x := lt_of_not_ge hx
      exact mul_le_mul_of_nonneg_right hx'.le zero_le
  have hsum := ENNReal.tsum_le_tsum hpt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ← om_apply, ← om_apply] at hsum
  have hfin1 : ∑' x, q x * (G x).toOuterMeasure E ≠ ⊤ := by
    rw [← PMF.toOuterMeasure_bind_apply]; exact om_ne_top _ _
  have hfin2 : ∑' x, p x * (G x).toOuterMeasure E ≠ ⊤ := by
    rw [← PMF.toOuterMeasure_bind_apply]; exact om_ne_top _ _
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, om_ne_top p A⟩) hsum
  rw [ENNReal.toReal_add hfin1 (om_ne_top p A), ENNReal.toReal_add hfin2 (om_ne_top q A)] at h2
  linarith
theorem close_bind {α β : Type*} {p q : PMF α} {ε : ℝ} (G : α → PMF β) (h : Close p q ε) :
    Close (p.bind G) (q.bind G) ε := by
  intro E
  rw [abs_le]
  constructor
  · have h1 := bind_sub_le q p G E
    have h2 := h {x | p x ≤ q x}
    rw [abs_le] at h2
    linarith [h2.1]
  · have h1 := bind_sub_le p q G E
    have h2 := h {x | q x ≤ p x}
    rw [abs_le] at h2
    linarith [h2.2]
theorem close_of_agree {β : Type*} (ND : β → Prop) {p p' q : PMF (Option β)} {ε : ℝ}
    (hagree : ∀ x, ND x → p (some x) = p' (some x)) (hqn : q none = 0)
    (hqb : ∀ x, ¬ ND x → q (some x) = 0) (h : Close p q ε) : Close p' q ε := by
  classical
  intro E
  set G : Set (Option β) := {y | ∃ x, y = some x ∧ ND x}
  have hG : ∀ y ∈ G, p y = p' y := by
    rintro y ⟨x, rfl, hx⟩; exact hagree x hx
  have hqG : ∀ y, y ∉ G → q y = 0 := by
    intro y hy
    rcases y with _ | x
    · exact hqn
    · exact hqb x fun hx => hy ⟨x, rfl, hx⟩
  have hsameG : ∀ s : Set (Option β), s ⊆ G → p.toOuterMeasure s = p'.toOuterMeasure s := by
    intro s hs
    rw [om_apply, om_apply]; congr 1; ext y
    unfold Set.indicator; split_ifs with hy
    · exact hG y (hs hy)
    · rfl
  have hqnull : ∀ s : Set (Option β), s ⊆ Gᶜ → q.toOuterMeasure s = 0 := by
    intro s hs
    rw [om_apply]; refine ENNReal.tsum_eq_zero.2 fun y => ?_
    unfold Set.indicator; split_ifs with hy
    · exact hqG y (hs hy)
    · rfl
  have hEG : Disjoint (E ∩ G) (E ∩ Gᶜ) :=
    Set.disjoint_left.2 fun y h1 h2 => h2.2 h1.2
  have hsplit : ∀ r : PMF (Option β), r.toOuterMeasure E =
      r.toOuterMeasure (E ∩ G) + r.toOuterMeasure (E ∩ Gᶜ) := fun r => by
    rw [← om_union r _ _ hEG, Set.inter_union_compl]
  have hGc : p.toOuterMeasure Gᶜ = p'.toOuterMeasure Gᶜ := by
    have h1 := om_compl p G
    have h2 := om_compl p' G
    rw [hsameG G le_rfl] at h1
    have hf : p'.toOuterMeasure G ≠ ⊤ := om_ne_top _ _
    have := h1.trans h2.symm
    exact (ENNReal.add_right_inj hf).1 this
  have hb : p'.toOuterMeasure (E ∩ Gᶜ) ≤ p.toOuterMeasure Gᶜ := by
    rw [hGc]; exact (p'.toOuterMeasure).mono Set.inter_subset_right
  have hE1 := h (E ∩ G)
  have hDisj2 : Disjoint (E ∩ G) Gᶜ := Set.disjoint_left.2 fun y h1 h2 => h2 h1.2
  have hE2 := h (E ∩ G ∪ Gᶜ)
  rw [om_union p _ _ hDisj2, om_union q _ _ hDisj2, hqnull Gᶜ le_rfl, add_zero,
    ENNReal.toReal_add (om_ne_top _ _) (om_ne_top _ _)] at hE2
  rw [hsplit p', hsplit q, hqnull (E ∩ Gᶜ) Set.inter_subset_right, add_zero,
    ENNReal.toReal_add (om_ne_top _ _) (om_ne_top _ _), ← hsameG (E ∩ G) Set.inter_subset_right]
  have hb' := ENNReal.toReal_mono (om_ne_top _ _) hb
  have hnn : 0 ≤ (p'.toOuterMeasure (E ∩ Gᶜ)).toReal := ENNReal.toReal_nonneg
  rw [abs_le] at hE1 hE2 ⊢
  constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2]
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2
variable {w K n : ℕ}
def firstMatch {m : ℕ} (S : Fin m → Elem w) (k : Word w) : Option (Word w) :=
  (List.finRange m).findSome? fun i => match S i with
    | some (k', v) => if k' = k then some v else none
    | none => none
def fmAnswer {m : ℕ} (S : Fin m → Elem w) : Option (Word w) → Option (Word w) → Option (Word w)
  | none, a => a
  | some k, a => match firstMatch S k with
    | some v => some v
    | none => a
def NoDupS {m : ℕ} (S : Fin m → Elem w) : Prop :=
  ∀ i j (k v v' : Word w), S i = some (k, v) → S j = some (k, v') → i = j
theorem firstMatch_some {m : ℕ} {S : Fin m → Elem w} {k v : Word w} (h : firstMatch S k = some v) :
    ∃ i, S i = some (k, v) := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨i, ?_⟩
  revert hi
  rcases S i with _ | ⟨k', v'⟩
  · intro hi; simp at hi
  · intro hi
    simp only at hi
    split_ifs at hi with hk
    · simp only [Option.some.injEq] at hi; rw [hk, hi]
theorem firstMatch_none {m : ℕ} {S : Fin m → Elem w} {k : Word w} (h : firstMatch S k = none) :
    ∀ i v, S i ≠ some (k, v) := by
  intro i v hi
  have := (List.findSome?_eq_none_iff.1 h) i (List.mem_finRange i)
  rw [hi] at this
  simp at this
theorem firstMatch_eq_findKey {m : ℕ} {S : Fin m → Elem w} (hS : NoDupS S) (k : Word w) :
    firstMatch S k = findKey S k := by
  classical
  unfold findKey
  by_cases h : ∃ i v, S i = some (k, v)
  · rw [dif_pos h]
    have hc := Classical.choose_spec (Classical.choose_spec h)
    rcases hfm : firstMatch S k with _ | v
    · exact absurd hc (firstMatch_none hfm _ _)
    · obtain ⟨i, hi⟩ := firstMatch_some hfm
      have := hS _ _ _ _ _ hi hc
      subst this
      have h2 := hi.symm.trans hc
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h2
      rw [h2]
  · rw [dif_neg h]
    rcases hfm : firstMatch S k with _ | v
    · rfl
    · obtain ⟨i, hi⟩ := firstMatch_some hfm
      exact absurd ⟨i, v, hi⟩ h
theorem firstMatch_ofFn {m : ℕ} (S : Fin m → Elem w) (k : Word w) :
    firstMatch S k = (List.ofFn fun i => match S i with
      | some (k', v) => if k' = k then some v else none
      | none => none).findSome? id := by
  unfold firstMatch
  generalize hg : (fun i : Fin m => match S i with
      | some (k', v) => if k' = k then some v else none
      | none => none) = g
  have : List.ofFn g = (List.finRange m).map g := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [this, List.findSome?_map]
  rfl
theorem firstMatch_append {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (k : Word w) :
    firstMatch (Fin.append S₁ S₂) k = (firstMatch S₁ k).or (firstMatch S₂ k) := by
  rw [firstMatch_ofFn, firstMatch_ofFn, firstMatch_ofFn, List.ofFn_add, List.findSome?_append]
  congr 2
  · congr 1; funext i
    have : (Fin.castLE (Nat.le_add_right m₁ m₂) i) = Fin.castAdd m₂ i := Fin.ext rfl
    rw [this, Fin.append_left]
  · congr 1; funext i
    rw [Fin.append_right]
theorem combAnswer_eq_fm {m₁ m₂ : ℕ} {S₁ : Fin m₁ → Elem w} {S₂ : Fin m₂ → Elem w}
    (h1 : NoDupS S₁) (h2 : NoDupS S₂) :
    combAnswer S₁ S₂ = fmAnswer (Fin.append S₁ S₂) := by
  funext q a
  rcases q with _ | k
  · rfl
  · simp only [combAnswer, fmAnswer, firstMatch_append, ← firstMatch_eq_findKey h1,
      ← firstMatch_eq_findKey h2]
    rcases firstMatch S₁ k <;> rcases firstMatch S₂ k <;> rfl
noncomputable def realLookupsG (ans : Option (Word w) → Option (Word w) → Option (Word w))
    (cmd : Option (Word w) → Fin 3 → Word w) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) :
    ℕ → Regs w K → Mem w → LHist w → PMF (Option (Regs w K × Mem w × LHist w))
  | 0, r, mem, h => PMF.pure (some (r, mem, h))
  | T + 1, r, mem, h =>
    (M.run O fuel (setIn r (cmd (a.next h))) mem).bind fun
      | none => PMF.pure none
      | some (r', mem', tr) =>
        realLookupsG ans cmd M fuel O a T r' mem' (h ++ [(ans (a.next h) (answer r'), tr)])
theorem realLookupsX_eq {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (h : LHist w),
      realLookupsX M fuel O a S₁ S₂ T r mem h =
        realLookupsG (combAnswer S₁ S₂) (lookupCmdX S₁ S₂) M fuel O a T r mem h
  | 0, r, mem, h => rfl
  | T + 1, r, mem, h => by
    simp only [realLookupsX, realLookupsG]
    congr 1; funext y
    rcases y with _ | ⟨r', mem', tr⟩
    · rfl
    · exact realLookupsX_eq M fuel O a S₁ S₂ T r' mem' _
abbrev AnsF (w m₁ m₂ : ℕ) :=
  (Fin m₁ → Elem w) → (Fin m₂ → Elem w) → Option (Word w) → Option (Word w) → Option (Word w)
noncomputable def contG {m₁ m₂ : ℕ} (ansF : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (s : Regs w K × Mem w × Trace) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  let S₁ := readArrAt (3 * n) m₁ s.2.1
  let S₂ := readArrAt (3 * n + 3 * m₁) m₂ s.2.1
  (realLookupsG (ansF S₁ S₂) (lookupCmdX S₁ S₂) M fuel O a T s.1 s.2.1 []).bind fun
    | none => PMF.pure none
    | some (r2, mem2, h) =>
      (M.run O fuel (setIn r2 extractCmd) mem2).map fun
        | none => none
        | some (_, mem3, te) => some (s.2.2, S₁, S₂, h, readArr n mem3, te)
noncomputable def realWithG (m₁ m₂ : ℕ) (ansF : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (a.input ∘ π))).bind fun
    | none => PMF.pure none
    | some s => contG ansF M fuel O a T s
noncomputable def realExpG (m₁ m₂ : ℕ) (ansF : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ)
    (a : OblivHT.Adversary w n) (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => realWithG m₁ m₂ ansF M fuel O a T π
theorem realWithX_eq (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ M fuel O a T π = realWithG m₁ m₂ combAnswer M fuel O a T π := by
  unfold realWithX realWithG
  congr 1; funext y
  rcases y with _ | ⟨r1, mem1, tb⟩
  · rfl
  · simp only [contG]
    rw [realLookupsX_eq]
    rfl
theorem realExpX_eq (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (a : OblivHT.Adversary w n) (T : ℕ) :
    realExpX m₁ m₂ M fuel a T = realExpG m₁ m₂ combAnswer M fuel a T := by
  unfold realExpX realExpG
  simp only [realWithX_eq]
theorem contG_supp {m₁ m₂ : ℕ} (ansF : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (s : Regs w K × Mem w × Trace) (x : OutcomeX w n m₁ m₂)
    (hx : some x ∈ (contG ansF M fuel O a T s).support) :
    x.1 = s.2.2 ∧ x.2.1 = readArrAt (3 * n) m₁ s.2.1 ∧
      x.2.2.1 = readArrAt (3 * n + 3 * m₁) m₂ s.2.1 := by
  unfold contG at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨z, -, hz⟩ := hx
  rcases z with _ | ⟨r2, mem2, h⟩
  · simp at hz
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨u, -, hu⟩ := hz
    rcases u with _ | ⟨_, mem3, te⟩
    · simp at hu
    · simp only [Option.some.injEq] at hu
      subst hu
      exact ⟨rfl, rfl, rfl⟩
theorem realWithG_agree {m₁ m₂ : ℕ} (ansF₁ ansF₂ : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ)
    (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
    (x : OutcomeX w n m₁ m₂) (hx : ansF₁ x.2.1 x.2.2.1 = ansF₂ x.2.1 x.2.2.1) :
    realWithG m₁ m₂ ansF₁ M fuel O a T π (some x) = realWithG m₁ m₂ ansF₂ M fuel O a T π (some x) := by
  unfold realWithG
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  congr 1
  rcases y with _ | s
  · rfl
  · simp only
    by_cases hs : readArrAt (3 * n) m₁ s.2.1 = x.2.1 ∧ readArrAt (3 * n + 3 * m₁) m₂ s.2.1 = x.2.2.1
    · have : ansF₁ (readArrAt (3 * n) m₁ s.2.1) (readArrAt (3 * n + 3 * m₁) m₂ s.2.1) =
          ansF₂ (readArrAt (3 * n) m₁ s.2.1) (readArrAt (3 * n + 3 * m₁) m₂ s.2.1) := by
        rw [hs.1, hs.2]; exact hx
      unfold contG; simp only; rw [this]
    · rw [(PMF.apply_eq_zero_iff _ _).2, (PMF.apply_eq_zero_iff _ _).2]
      · intro hm; obtain ⟨-, h1, h2⟩ := contG_supp _ _ _ _ _ _ _ _ hm
        exact hs ⟨h1.symm, h2.symm⟩
      · intro hm; obtain ⟨-, h1, h2⟩ := contG_supp _ _ _ _ _ _ _ _ hm
        exact hs ⟨h1.symm, h2.symm⟩
theorem realExpG_agree {m₁ m₂ : ℕ} (ansF₁ ansF₂ : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ)
    (a : OblivHT.Adversary w n) (T : ℕ)
    (x : OutcomeX w n m₁ m₂) (hx : ansF₁ x.2.1 x.2.2.1 = ansF₂ x.2.1 x.2.2.1) :
    realExpG m₁ m₂ ansF₁ M fuel a T (some x) = realExpG m₁ m₂ ansF₂ M fuel a T (some x) := by
  unfold realExpG
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun O => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  congr 1
  refine tsum_congr fun π => ?_
  rw [realWithG_agree ansF₁ ansF₂ M fuel O a T π x hx]
theorem noDup_placeArr {m : ℕ} {I : Fin n → Elem w} (hI : DistinctKeys I)
    {f : Fin m → Option (Fin n)} (hf : ∀ p q i, f p = some i → f q = some i → p = q)
    (σ : Equiv.Perm (Fin m)) : NoDupS (placeArr I f ∘ σ) := by
  intro i j k v v' hi hj
  simp only [Function.comp, placeArr] at hi hj
  cases hfi : f (σ i) with
  | none => rw [hfi] at hi; simp at hi
  | some i1 =>
    cases hfj : f (σ j) with
    | none => rw [hfj] at hj; simp at hj
    | some j1 =>
      rw [hfi] at hi; rw [hfj] at hj
      simp only at hi hj
      have := hI _ _ _ _ _ hi hj
      subst this
      exact σ.injective (hf _ _ _ hfi hfj)
theorem idealX_supp {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂)
    (hκ : KernelOK κ) (a : OblivHT.Adversary w n) (hI : DistinctKeys a.input) (T : ℕ)
    (y : Option (OutcomeX w n m₁ m₂)) (hy : y ∈ (idealExpX m₁ m₂ Sim κ a T).support) :
    ∃ x, y = some x ∧ NoDupS x.2.1 ∧ NoDupS x.2.2.1 := by
  unfold idealExpX at hy
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨S, -, f, hf, σ₁, -, σ₂, -, σ, -, rfl⟩ := hy
  refine ⟨_, rfl, ?_, ?_⟩
  · exact noDup_placeArr hI (hκ _ _ _ _ f hf).1 σ₁
  · exact noDup_placeArr hI (hκ _ _ _ _ f hf).2.1 σ₂
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
theorem map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  List.ext_getElem (by simp) (fun i h1 h2 => by simp)
theorem findSome?_congr' {α β : Type} (f g : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (by simp),
      findSome?_congr' f g l (fun x hx => h x (by simp [hx]))]
def fnd {m : ℕ} (S : Fin m → Elem w) : Option (Word w) → Option (Word w)
  | none => none
  | some k => firstMatch S k
theorem fmAnswer_fnd {m : ℕ} (S : Fin m → Elem w) (q : Option (Word w)) (a : Option (Word w)) :
    fmAnswer S q a = match fnd S q with
      | some v => some v
      | none => a := by
  cases q <;> rfl
theorem privM_read (A m : ℕ) (S : Fin m → Elem w) (Q : List (Option (Word w))) (i c : ℕ) (hi : i < m)
    (hc : c < 3) : privM A m S Q (A + 3 * i + c) = slotEnc (S ⟨i, hi⟩) Q ⟨c, hc⟩ := by
  unfold privM
  rw [dif_pos (by omega)]
  have e1 : (A + 3 * i + c - A) / 3 = i := by omega
  have e2 : (A + 3 * i + c - A) % 3 = c := by omega
  simp only [e1, e2]
theorem mg_mid (A D : ℕ) (b mi : Mem w) (a : ℕ) (h1 : A ≤ a) (h2 : a < A + D) : mg A D b mi a = b a := by
  simp only [mg]; rw [if_neg (by omega), if_pos h2]
theorem wv_ne_zero (hw : 3 ≤ w) {a : ℕ} (h0 : 0 < a) (ha : a < 8) : wv w a ≠ Word.zero w := by
  rw [zero_eq_wv]; exact wv_inj hw ha (by norm_num) (by omega)
def fmJ (A : ℕ) (mem : Mem w) (k fl : Word w) (j : ℕ) : Option (Word w) :=
  (List.range j).findSome? fun i =>
    if mtW k fl (mem (A + 3 * i)) (mem (A + 3 * i + 1)) then some (mem (A + 3 * i + 2)) else none
theorem scanUpd_low (m1 : ℕ) (r : R1 w) (i : Fin (1021 + 3)) (hi : i.val < 993) :
    scanUpd m1 r i = r i := by
  unfold scanUpd
  split_ifs <;> first | rfl | rw [upd_low _ _ _ _ hi (by decide), upd_low _ _ _ _ hi (by decide)]
theorem scanUpd_fd (m1 : ℕ) (r : R1 w) :
    scanUpd m1 r iFd = (if mtW (r 1) (r 2) (r iB0) (r iB1) ∧ (r iFd).val = 0 then
      (if (r iLi).val < m1 then wv w 1 else wv w 2) else r iFd) ∧
    scanUpd m1 r iFv = (if mtW (r 1) (r 2) (r iB0) (r iB1) ∧ (r iFd).val = 0 then r iB2 else r iFv) := by
  unfold scanUpd
  split_ifs <;> simp [iFd, iFv]
theorem nxtS_fd (r : R1 w) (k : ℕ) : nxtS r k iFd = r iFd ∧ nxtS r k iFv = r iFv := by
  simp [nxtS, iFd, iFv, iLi, iLs, iB0, iB1, iB2]
theorem r5_fd (r : R1 w) (v0 v1 v2 : Word w) : r5 r v0 v1 v2 iFd = r iFd ∧ r5 r v0 v1 v2 iFv = r iFv := by
  simp [r5, iFd, iFv, iLs, iB0, iB1, iB2]
theorem fmJ_succ (A : ℕ) (mem : Mem w) (k fl : Word w) (j : ℕ) :
    fmJ A mem k fl (j + 1) = (fmJ A mem k fl j).or
      (if mtW k fl (mem (A + 3 * j)) (mem (A + 3 * j + 1)) then some (mem (A + 3 * j + 2)) else none) := by
  unfold fmJ; rw [List.range_succ, List.findSome?_append]
  congr 1
  simp only [List.findSome?_cons, List.findSome?_nil]
  split_ifs <;> rfl
theorem fmJ_mono (A : ℕ) (mem : Mem w) (k fl : Word w) (j : ℕ) (v : Word w)
    (h : fmJ A mem k fl j = some v) : ∀ d, fmJ A mem k fl (j + d) = some v
  | 0 => h
  | d + 1 => by rw [← Nat.add_assoc, fmJ_succ, fmJ_mono A mem k fl j v h d]; rfl
theorem fmJ_none_le (A : ℕ) (mem : Mem w) (k fl : Word w) (j : ℕ) :
    ∀ d, fmJ A mem k fl (j + d) = none → fmJ A mem k fl j = none
  | 0, h => h
  | d + 1, h => by
    rw [← Nat.add_assoc, fmJ_succ, Option.or_eq_none_iff] at h
    exact fmJ_none_le A mem k fl j d h.1
theorem loopR_li (src : ℕ) (upd : R1 w → R1 w) (mem : Mem w) (r0 : R1 w) (hl0 : (r0 iLi).val = 0) :
    ∀ j, j < 2 ^ w → ((loopR src upd mem r0 j) iLi).val = j
  | 0, _ => hl0
  | j + 1, hj => (nxtS_val (r := upd (r5 (loopR src upd mem r0 j) (mem (src + 3 * j))
      (mem (src + 3 * j + 1)) (mem (src + 3 * j + 2)))) hj).1
theorem scan_fd (hw : 3 ≤ w) (m1 A : ℕ) (mem : Mem w) (r0 : R1 w) (h0 : (r0 iFd).val = 0)
    (hl0 : (r0 iLi).val = 0) : ∀ j, j < 2 ^ w →
    (fmJ A mem (r0 1) (r0 2) j = none ∧ ((loopR A (scanUpd m1) mem r0 j) iFd).val = 0) ∨
    (∃ v, fmJ A mem (r0 1) (r0 2) j = some v ∧
      ((loopR A (scanUpd m1) mem r0 j) iFd).val =
        (if (fmJ A mem (r0 1) (r0 2) (min j m1)).isSome then 1 else 2) ∧
      (loopR A (scanUpd m1) mem r0 j) iFv = v)
  | 0, _ => Or.inl ⟨rfl, h0⟩
  | j + 1, hj => by
    have ih := scan_fd hw m1 A mem r0 h0 hl0 j (by omega)
    set R := loopR A (scanUpd m1) mem r0 j with hRdef
    have hR1 : R 1 = r0 1 := loopR_low A (scanUpd m1) (scanUpd_low m1) mem r0 j 1 (by decide)
    have hR2 : R 2 = r0 2 := loopR_low A (scanUpd m1) (scanUpd_low m1) mem r0 j 2 (by decide)
    have hRi : (R iLi).val = j := loopR_li A (scanUpd m1) mem r0 hl0 j (by omega)
    obtain ⟨-, b2, b3, b4, b5, b6, b7⟩ := r5_val R (mem (A + 3 * j)) (mem (A + 3 * j + 1))
      (mem (A + 3 * j + 2))
    obtain ⟨g1, g2⟩ := r5_fd R (mem (A + 3 * j)) (mem (A + 3 * j + 1)) (mem (A + 3 * j + 2))
    have hL : loopR A (scanUpd m1) mem r0 (j + 1) = nxtS (scanUpd m1 (r5 R (mem (A + 3 * j))
        (mem (A + 3 * j + 1)) (mem (A + 3 * j + 2)))) (j + 1) := rfl
    have hfj := fmJ_succ A mem (r0 1) (r0 2) j
    obtain ⟨f1, f2⟩ := nxtS_fd (scanUpd m1 (r5 R (mem (A + 3 * j)) (mem (A + 3 * j + 1))
      (mem (A + 3 * j + 2)))) (j + 1)
    obtain ⟨u1, u2⟩ := scanUpd_fd m1 (r5 R (mem (A + 3 * j)) (mem (A + 3 * j + 1)) (mem (A + 3 * j + 2)))
    rw [hL, f1, f2, u1, u2, b2, b3, b4, b5, b6, b7, g1, g2, hR1, hR2, hfj, hRi]
    have v1 : (wv w 1).val = 1 := wv_val (lt_pw hw (by norm_num))
    have v2 : (wv w 2).val = 2 := wv_val (lt_pw hw (by norm_num))
    rcases ih with ⟨e1, e2⟩ | ⟨v, e1, e2, e3⟩
    · rw [e1]
      by_cases hm : mtW (r0 1) (r0 2) (mem (A + 3 * j)) (mem (A + 3 * j + 1))
      · have c1 : mtW (r0 1) (r0 2) (mem (A + 3 * j)) (mem (A + 3 * j + 1)) ∧ (R iFd).val = 0 :=
          And.intro hm e2
        rw [if_pos c1, if_pos c1, if_pos hm]
        refine Or.inr ⟨_, rfl, ?_, rfl⟩
        by_cases hj1 : j < m1
        · rw [if_pos hj1, v1, show min (j + 1) m1 = j + 1 by omega, hfj, e1, if_pos hm]; rfl
        · rw [if_neg hj1, v2, show min (j + 1) m1 = m1 by omega,
            fmJ_none_le A mem _ _ m1 (j - m1) (by rw [show m1 + (j - m1) = j by omega]; exact e1)]
          rfl
      · have c1 : ¬ (mtW (r0 1) (r0 2) (mem (A + 3 * j)) (mem (A + 3 * j + 1)) ∧ (R iFd).val = 0) :=
          fun h => hm h.1
        rw [if_neg c1, if_neg c1, if_neg hm]
        exact Or.inl ⟨rfl, e2⟩
    · have c1 : ¬ (mtW (r0 1) (r0 2) (mem (A + 3 * j)) (mem (A + 3 * j + 1)) ∧ (R iFd).val = 0) :=
        fun h => by have := h.2; rw [e2] at this; split_ifs at this
      rw [e1, if_neg c1, if_neg c1]
      refine Or.inr ⟨v, rfl, ?_, e3⟩
      rw [e2]
      by_cases hj1 : j < m1
      · rw [show min (j + 1) m1 = j + 1 by omega, show min j m1 = j by omega, e1,
          fmJ_mono A mem _ _ j v e1 1]
      · rw [show min (j + 1) m1 = m1 by omega, show min j m1 = m1 by omega]
section scanmem
variable (hw : 3 ≤ w) (A D m : ℕ) (hD : 3 * m ≤ D)
include hD in
theorem priv_read (S : Fin m → Elem w) (Q : List (Option (Word w))) (mi : Mem w) (i c : ℕ) (hi : i < m)
    (hc : c < 3) : mg A D (privM A m S Q) mi (A + 3 * i + c) = slotEnc (S ⟨i, hi⟩) Q ⟨c, hc⟩ := by
  rw [mg_mid A D _ mi _ (by omega) (by omega), privM_read A m S Q i c hi hc]
include hw in
theorem scanG_slot (e : Elem w) (Q : List (Option (Word w))) (q : Option (Word w)) (c : Fin 3) :
    scanG ((lookupCmd q) 1) ((lookupCmd q) 2) (slotEnc e Q 0) (slotEnc e Q 1) (slotEnc e Q 2) c =
      slotEnc e (Q ++ [q]) c := by
  have h1 : wv w 1 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
  have h2 : wv w 2 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
  have h01 : Word.zero w ≠ wv w 1 := fun e => h1 e.symm
  rcases e with _ | ⟨k', v⟩
  · fin_cases c <;> simp [scanG, slotEnc, mtW]
  · rcases q with _ | k
    · fin_cases c <;> simp [scanG, slotEnc, mtW, lookupCmd, h01]
    · have hfl : (lookupCmd (some k) : Fin 3 → Word w) 2 = wv w 1 := rfl
      have hk : (lookupCmd (some k) : Fin 3 → Word w) 1 = k := rfl
      rw [hfl, hk]
      fin_cases c
      · by_cases hq : some k' ∈ Q
        · by_cases hkk : k' = k
          · subst hkk; simp [scanG, slotEnc, mtW, hq, h2]
          · simp [scanG, slotEnc, mtW, hq, hkk]
        · by_cases hkk : k' = k
          · subst hkk; simp [scanG, slotEnc, mtW, hq, h1]
          · simp [scanG, slotEnc, mtW, hq, hkk]
      · simp [scanG, slotEnc]
      · simp [scanG, slotEnc]
include hw hD in
theorem scan_mem (S : Fin m → Elem w) (Q : List (Option (Word w))) (mi : Mem w) (q : Option (Word w)) :
    loopM A A scanG (mg A D (privM A m S Q) mi) ((lookupCmd q) 1) ((lookupCmd q) 2) m =
      mg A D (privM A m S (Q ++ [q])) mi := by
  funext a
  unfold loopM
  split_ifs with h
  · have hq : (a - A) / 3 < m := by omega
    have r0 := priv_read A D m hD S Q mi ((a - A) / 3) 0 hq (by norm_num)
    simp only [Nat.add_zero] at r0
    rw [r0, priv_read A D m hD S Q mi _ 1 hq (by norm_num), priv_read A D m hD S Q mi _ 2 hq (by norm_num)]
    rw [mg_mid A D _ mi a h.1 (by omega)]
    have hrd : privM A m S (Q ++ [q]) a = slotEnc (S ⟨(a - A) / 3, hq⟩) (Q ++ [q])
        ⟨(a - A) % 3, Nat.mod_lt _ (by norm_num)⟩ := by
      have := privM_read A m S (Q ++ [q]) ((a - A) / 3) ((a - A) % 3) hq (Nat.mod_lt _ (by norm_num))
      rwa [show A + 3 * ((a - A) / 3) + (a - A) % 3 = a by omega] at this
    rw [hrd, ← scanG_slot hw (S ⟨(a - A) / 3, hq⟩) Q q]
    rfl
  · simp only [mg, privM]
    split_ifs <;> first | rfl | omega
end scanmem
theorem fmJ_eq (hw : 3 ≤ w) (A D m : ℕ) (hD : 3 * m ≤ D) (S : Fin m → Elem w)
    (Q : List (Option (Word w))) (mi : Mem w) (q : Option (Word w)) (j : ℕ) (hj : j ≤ m) :
    fmJ A (mg A D (privM A m S Q) mi) ((lookupCmd q) 1) ((lookupCmd q) 2) j =
      fnd (fun i : Fin j => S (Fin.castLE hj i)) q := by
  have h1 : wv w 1 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
  have h2 : wv w 2 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
  set g : ℕ → Option (Word w) := fun i => if h : i < m then
    (match S ⟨i, h⟩ with
      | some (k', v) => if k' = (lookupCmd q) 1 then some v else none
      | none => none) else none with hg
  have hcong : fmJ A (mg A D (privM A m S Q) mi) ((lookupCmd q) 1) ((lookupCmd q) 2) j =
      (List.range j).findSome? (fun i => if (lookupCmd q : Fin 3 → Word w) 2 = wv w 1 then g i else none) := by
    unfold fmJ
    apply findSome?_congr'
    intro i hi
    have hi' : i < m := by have := List.mem_range.1 hi; omega
    have r0 := priv_read A D m hD S Q mi i 0 hi' (by norm_num)
    simp only [Nat.add_zero] at r0
    rw [r0, priv_read A D m hD S Q mi i 1 hi' (by norm_num), priv_read A D m hD S Q mi i 2 hi' (by norm_num)]
    simp only [hg, dif_pos hi']
    rcases S ⟨i, hi'⟩ with _ | ⟨k', v⟩
    · simp [mtW, slotEnc]
    · by_cases hq : some k' ∈ Q
      · simp [mtW, slotEnc, hq, h2, eq_comm, ite_and]
      · simp [mtW, slotEnc, hq, h1, eq_comm, ite_and]
  rw [hcong]
  rcases q with _ | k
  · have : (lookupCmd none : Fin 3 → Word w) 2 ≠ wv w 1 := fun e => h1 e.symm
    simp only [if_neg this]
    clear hcong hg
    induction j with
    | zero => rfl
    | succ j _ => simp [fnd]
  · simp only [show (lookupCmd (some k) : Fin 3 → Word w) 2 = wv w 1 from rfl, if_true]
    show _ = firstMatch _ k
    unfold firstMatch
    rw [← map_val_finRange, List.findSome?_map]
    apply findSome?_congr'
    intro i _
    simp only [Function.comp_apply, hg, dif_pos (show i.val < m by have := i.isLt; omega)]
    rfl
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
theorem scanUpd_keep (m1 : ℕ) (r : R1 w) (i : Fin (1021 + 3)) (h1 : i ≠ iFd) (h2 : i ≠ iFv) :
    scanUpd m1 r i = r i := by
  unfold scanUpd
  split_ifs <;> first | rfl | rw [Function.update_of_ne h2, Function.update_of_ne h1]
theorem loopR_keep (src : ℕ) (upd : R1 w → R1 w) (i : Fin (1021 + 3)) (hu : ∀ r, upd r i = r i)
    (h1 : i ≠ iLi) (h2 : i ≠ iLs) (h3 : i ≠ iB0) (h4 : i ≠ iB1) (h5 : i ≠ iB2)
    (mem : Mem w) (r0 : R1 w) : ∀ j, loopR src upd mem r0 j i = r0 i
  | 0 => rfl
  | j + 1 => by
    simp only [loopR, nxtS, r5]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1, hu]
    simp only [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2]
    exact loopR_keep src upd i hu h1 h2 h3 h4 h5 mem r0 j
theorem ne_of_val {a b : Fin (1021 + 3)} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg _ e)
section look
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w)
  (hA : 3 * P.n + 3 * P.m ≤ P.A) (hD : 3 * P.m ≤ P.D) (hm : P.m < 2 ^ w) (hpL : P.pL < 2 ^ w * 2 ^ w)
include hw hD hm hpL in
theorem lookup_run (rW : R1 w) (ri : Regs w 990) (hR : RelR rW ri) (S : Fin P.m → Elem w)
    {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (hm1 : P.m1 ≤ P.m)
    (hS1 : ∀ k, (findKey S₁ k).isSome = (firstMatch (fun i : Fin P.m1 => S (Fin.castLE hm1 i)) k).isSome)
    (hS12 : ∀ k, (firstMatch S k).isSome = ((findKey S₁ k).isSome || (findKey S₂ k).isSome))
    (Q : List (Option (Word w))) (mi : Mem w) (q : Option (Word w)) (f : ℕ) :
    ∃ LR : Regs w 990 → R1 w, (∀ x, RelR (LR x) x ∧ answer (LR x) = fmAnswer S q (answer x)) ∧
      (W P M).run O (P.pL + 2 + (6 * P.m + 1) + (f + 1)) (setIn rW (lookupCmd q))
          (mg P.A P.D (privM P.A P.m S Q) mi) =
        (M.run O f (setIn ri (lookupCmdX S₁ S₂ q)) mi).map (Option.map fun x =>
          (LR x.1, mg P.A P.D (privM P.A P.m S (Q ++ [q])) x.2.1,
            loopTr P.A P.A P.m ++ shT P.A P.D x.2.2)) := by
  set r := setIn rW (lookupCmd q) with hr
  set mem := mg P.A P.D (privM P.A P.m S Q) mi with hmem
  have hc : ∀ i : Fin (1021 + 3), 993 ≤ i.val → r i = Word.zero w := setIn_ctl rW ri hR _
  have h0 : (r iPh).val = 0 := by rw [hc iPh (by decide)]; rfl
  have hr2 : r 2 = (lookupCmd q) 2 := rfl
  have h2 : r 2 ≠ wv w 4 := by
    rw [hr2]; cases q
    · show Word.zero w ≠ wv w 4
      rw [zero_eq_wv]; exact wv_inj hw (by norm_num) (by norm_num) (by norm_num)
    · exact wv_inj hw (by norm_num) (by norm_num) (by norm_num)
  have hk : kOf r = 1 := by
    have e : r 0 = wv w 1 := by cases q <;> rfl
    have ne : wv w 1 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
    simp [kOf, e, ne]
  have hpad : padOf P (kOf r) = P.pL := by simp [padOf, hk]
  have hpre := pre_det P M O hw r mem h0 h2 (by rw [hpad]; exact hpL)
  rw [hpad] at hpre
  set r0 := padEnd P r with hr0
  have hph4 : (r0 iPh).val = 4 := by rw [hr0, padEnd_ph hw, hk]; rfl
  have hct : ∀ i : Fin (1021 + 3), i ≠ iPh → i ≠ iPc → i ≠ iKd → i ≠ iPd → r0 i = r i :=
    fun i a b c d => padEnd_apply P r i a b c d
  have hli : (r0 iLi).val = 0 := by
    rw [hct iLi (by decide) (by decide) (by decide) (by decide), hc iLi (by decide)]; rfl
  have hls : (r0 iLs).val = 0 := by
    rw [hct iLs (by decide) (by decide) (by decide) (by decide), hc iLs (by decide)]; rfl
  have hfd : (r0 iFd).val = 0 := by
    rw [hct iFd (by decide) (by decide) (by decide) (by decide), hc iFd (by decide)]; rfl
  have h1' : r0 1 = (lookupCmd q) 1 := by rw [hct 1 (by decide) (by decide) (by decide) (by decide)]; rfl
  have h2' : r0 2 = (lookupCmd q) 2 := by rw [hct 2 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hkd : (r0 iKd).val = 1 := by
    rw [hr0, padEnd_kd, hk]; exact wv_val (lt_pw hw (by norm_num))
  obtain ⟨hex, c1, c2, c3, -, -⟩ := loop_det P.A P.A P.m scanG (scanUpd P.m1) scanExit (W P M) O 4
    (fun r h => sel_scan P M r h)
    (fun r => ⟨scanUpd_keep P.m1 r iPh (by decide) (by decide), scanUpd_low P.m1 r 1 (by decide),
      scanUpd_low P.m1 r 2 (by decide)⟩) hw (Or.inl rfl) hm r0 mem hph4 hli hls P.m le_rfl
  set RL := loopR P.A (scanUpd P.m1) mem r0 P.m with hRL
  set rS := scanExit RL with hrS
  have hsk : (W P M).step RL = .sample 1 Nat.one_pos (fun _ => rS) := by
    rw [sel_scan P M _ c1]; unfold slotOp; rw [if_pos c3, if_neg (by omega)]
  have hdet := hpre.trans (hex.trans (DetExec.skip hsk (DetExec.refl _ _)))
  have hmS : loopM P.A P.A scanG mem (r0 1) (r0 2) P.m = mg P.A P.D (privM P.A P.m S (Q ++ [q])) mi := by
    rw [h1', h2', hmem]; exact scan_mem hw P.A P.D P.m hD S Q mi q
  rw [hmS] at hdet
  have hfj := scan_fd hw P.m1 P.A mem r0 hfd hli P.m hm
  have hSS : (fun i : Fin P.m => S (Fin.castLE le_rfl i)) = S := funext fun i => congrArg S (Fin.ext rfl)
  rw [h1', h2', hmem, fmJ_eq hw P.A P.D P.m hD S Q mi q P.m le_rfl, hSS, show min P.m P.m1 = P.m1 by omega,
    fmJ_eq hw P.A P.D P.m hD S Q mi q P.m1 hm1, ← hmem, ← hRL] at hfj
  have hRL_low : ∀ i : Fin (1021 + 3), i.val < 993 → RL i = r i := fun i hi => by
    rw [hRL, loopR_low _ _ (scanUpd_low P.m1) _ _ _ i hi, hr0, padEnd_low P r i hi]
  have hS_fd : rS iFd = RL iFd ∧ rS iFv = RL iFv := by
    simp [hrS, scanExit, iFd, iFv, iPh]
  have hS_ph : (rS iPh).val = 2 := by
    simp [hrS, scanExit, iPh, wv_val (lt_pw hw (show 2 < 8 by norm_num))]
  have hS_kd : (rS iKd).val = 1 := by
    have : rS iKd = r0 iKd := by
      simp only [hrS, scanExit]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hRL]
      exact loopR_keep _ _ iKd (fun r => scanUpd_keep P.m1 r iKd (by decide) (by decide)) (by decide)
        (by decide) (by decide) (by decide) (by decide) _ _ _
    rw [this]; exact hkd
  have hcmd : rd h990 rS = setIn ri (lookupCmdX S₁ S₂ q) := by
    funext ⟨iv, hiv⟩
    show rS ⟨iv, by omega⟩ = setIn ri (lookupCmdX S₁ S₂ q) ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | iv
    · simp only [hrS, scanExit]
      rw [Function.update_of_ne (ne_of_val (by simp)), Function.update_of_ne (ne_of_val (by simp [iPh])),
        hRL_low _ (by simp)]
      show (lookupCmd q) 0 = lookupCmdX S₁ S₂ q 0
      cases q with
      | none => rfl
      | some k => simp only [lookupCmdX]; split_ifs <;> rfl
    · simp only [hrS, scanExit]
      rw [Function.update_of_ne (ne_of_val (by simp)), Function.update_of_ne (ne_of_val (by simp [iPh])),
        hRL_low _ (by simp)]
      show (lookupCmd q) 1 = lookupCmdX S₁ S₂ q 1
      cases q with
      | none => rfl
      | some k => simp only [lookupCmdX]; split_ifs <;> rfl
    · simp only [hrS, scanExit]
      rw [show (⟨2, by omega⟩ : Fin (1021 + 3)) = 2 from rfl, Function.update_self,
        hRL_low 2 (by norm_num)]
      show _ = lookupCmdX S₁ S₂ q 2
      rcases hfj with ⟨e1, e2⟩ | ⟨v, e1, e2, -⟩
      · rw [if_neg (by omega), if_neg (by omega)]
        cases q with
        | none => rfl
        | some k =>
          have hn := hS12 k
          simp only [fnd] at e1
          rw [e1, Option.isSome_none, eq_comm, Bool.or_eq_false_iff] at hn
          simp only [lookupCmdX, hn.1, hn.2, Bool.false_eq_true, if_false]
          rfl
      · cases q with
        | none => simp [fnd] at e1
        | some k =>
          simp only [fnd] at e1 e2
          by_cases hk1 : (firstMatch (fun i : Fin P.m1 => S (Fin.castLE hm1 i)) k).isSome = true
          · simp only [hk1, if_true] at e2
            rw [if_pos e2]
            simp only [lookupCmdX, hS1, hk1, if_true]
            rfl
          · simp only [hk1, Bool.false_eq_true, if_false] at e2
            rw [if_neg (by omega), if_pos e2]
            have h2' := hS12 k
            rw [e1, Option.isSome_some, hS1, Bool.eq_false_iff.2 hk1, Bool.false_or] at h2'
            simp only [lookupCmdX, hS1, Bool.eq_false_iff.2 hk1, Bool.false_eq_true, if_false, ← h2', if_true]
            rfl
    · simp only [hrS, scanExit]
      rw [Function.update_of_ne (ne_of_val (by simp)), Function.update_of_ne (ne_of_val (by simp [iPh]; omega)),
        hRL_low _ (by simp; omega)]
      simp only [hr, setIn]
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact hR.2 _ (by simp; omega) (by simp)
  have hret : ∀ r', InC rS r' → retF r' = finR r'
      (if (r' iFd).val ≠ 0 then wv w 1 else r' 0) (if (r' iFd).val ≠ 0 then r' iFv else r' 1) := by
    intro r' h'
    have : (r' iKd).val = 1 := by rw [h' iKd (by decide)]; exact hS_kd
    unfold retF; rw [if_neg (by omega), if_pos this]
  have hpost0 : ∀ r' mem', InC rS r' → ∀ g, g < 1 → (W P M).run O g (retF r') mem' = PMF.pure none := by
    intro r' mem' _ g hg
    rw [Nat.lt_one_iff.1 hg]; rfl
  have hpost1 : ∀ r' mem', InC rS r' → ∀ e, (W P M).run O (1 + e) (retF r') mem' =
      (W P M).run O 1 (retF r') mem' := by
    intro r' mem' h' e
    rw [hret r' h', Nat.add_comm, run_finR, show (1 : ℕ) = 0 + 1 from rfl, run_finR]
  refine ⟨fun x => finR (ext rS x) (if (rS iFd).val ≠ 0 then wv w 1 else x 0)
    (if (rS iFd).val ≠ 0 then rS iFv else x 1), fun x => ⟨?_, ?_⟩, ?_⟩
  · apply relR_finR
    intro i hi h3
    simp only [ext]; rw [dif_pos hi]
  · rw [answer_finR, fmAnswer_fnd]
    rcases hfj with ⟨e1, e2⟩ | ⟨v, e1, e2, e3⟩
    · have c : ¬ ((rS iFd).val ≠ 0) := by rw [hS_fd.1]; omega
      simp only [c, if_false, e1]; rfl
    · have c : (rS iFd).val ≠ 0 := by rw [hS_fd.1, e2]; split_ifs <;> omega
      simp only [c, if_true, ne_eq, not_false_eq_true, hS_fd.2, e3, e1]
      simp [wv]
  rw [show P.pL + 2 + (6 * P.m + 1) + (f + 1) = (P.pL + 2 + (6 * P.m + 1)) + (f + 1) from rfl,
    hdet.run_prefix, inner_sim P M O 1 rS hS_ph hpost0 hpost1 f, hcmd, mg_comp]
  rw [bind_eq_map _ _ (Option.map fun x => (finR (ext rS x.1)
      (if (rS iFd).val ≠ 0 then wv w 1 else x.1 0) (if (rS iFd).val ≠ 0 then rS iFv else x.1 1),
      mg P.A P.D (privM P.A P.m S (Q ++ [q])) x.2.1, shT P.A P.D x.2.2)), PMF.map_comp]
  · congr 1
    funext o
    rcases o with _ | ⟨ri', mi', ti⟩
    · rfl
    · simp [prependOut, loopTr]
  · intro o
    rcases o with _ | ⟨ri', mi', ti⟩
    · rfl
    · simp only [contI, Option.map_some]
      have hin := inC_ext (inC_self rS) ri'
      rw [hret _ hin, show (1 : ℕ) = 0 + 1 from rfl, run_finR, PMF.pure_map, mg_mg]
      have e1 : (ext rS ri') iFd = rS iFd := by simp [ext, iFd]
      have e2 : (ext rS ri') iFv = rS iFv := by simp [ext, iFv]
      have e3 : (ext rS ri') 0 = ri' 0 := ext_lo rS ri' 0 (by simp)
      have e4 : (ext rS ri') 1 = ri' 1 := ext_lo rS ri' 1 (by simp)
      simp [prependOut, e1, e2, e3, e4]
end look
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2
variable {w K n : ℕ}
def liftH (fL : Trace → Trace) (h : LHist w) : LHist w := h.map fun p => (p.1, fL p.2)
def aIn (fL : Trace → Trace) (a : OblivHT.Adversary w n) : OblivHT.Adversary w n :=
  ⟨a.input, fun h => a.next (liftH fL h)⟩
theorem liftH_length (fL : Trace → Trace) (h : LHist w) : (liftH fL h).length = h.length :=
  List.length_map _
theorem liftH_take (fL : Trace → Trace) (h : LHist w) (i : ℕ) :
    liftH fL (h.take i) = (liftH fL h).take i := List.map_take
theorem liftH_append (fL : Trace → Trace) (h h' : LHist w) :
    liftH fL (h ++ h') = liftH fL h ++ liftH fL h' := List.map_append
theorem queried_aIn (fL : Trace → Trace) (a : OblivHT.Adversary w n) (h : LHist w) :
    queried (aIn fL a) h = queried a (liftH fL h) := by
  unfold queried
  rw [liftH_length]
  congr 1; funext i
  simp only [aIn, liftH_take]
theorem valid_aIn (fL : Trace → Trace) (a : OblivHT.Adversary w n) (ha : Valid a) :
    Valid (aIn fL a) :=
  ⟨ha.1, fun h k hk => by rw [queried_aIn]; exact ha.2 _ k hk⟩
def SameReals {m : ℕ} (C A : Fin n → Elem w) (B : Fin m → Elem w) : Prop :=
  ∀ e : Word w × Word w, (Finset.univ.filter fun i => C i = some e).card =
    (Finset.univ.filter fun i => A i = some e).card + (Finset.univ.filter fun j => B j = some e).card
def MergeOK {m : ℕ} (Mg : (Fin n → Elem w) → (Fin m → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (ν : PMF Trace) : Prop :=
  ∀ (A C : Fin n → Elem w) (B : Fin m → Elem w), SameReals C A B →
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ₁ : Equiv.Perm (Fin m) => Mg (A ∘ ⇑σ) (B ∘ ⇑σ₁)) =
    ν.bind fun t => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) => (C ∘ ⇑σ, t)
def MergeOK2 {m₁ m₂ : ℕ}
    (Mg : (Fin n → Elem w) → (Fin (m₁ + m₂) → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (ν : PMF Trace) : Prop :=
  ∀ (A C : Fin n → Elem w) (B₁ : Fin m₁ → Elem w) (B₂ : Fin m₂ → Elem w),
    SameReals C A (Fin.append B₁ B₂) →
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind (fun σ₁ : Equiv.Perm (Fin m₁) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun σ₂ : Equiv.Perm (Fin m₂) =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ : Equiv.Perm (Fin n) =>
          Mg (A ∘ ⇑σ) (Fin.append (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂))) =
    ν.bind fun t => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) => (C ∘ ⇑σ, t)
noncomputable def Gk {m₁ m₂ : ℕ} (fB fL fE : Trace → Trace)
    (Mg : (Fin n → Elem w) → (Fin (m₁ + m₂) → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (a : OblivHT.Adversary w n) : Option (OutcomeX w n m₁ m₂) → PMF (Option (Outcome w n))
  | none => PMF.pure none
  | some (tb, S₁, S₂, h, out, te) =>
    (Mg out (unvisited (Fin.append S₁ S₂) (queried (aIn fL a) h))).map fun p =>
      some (fB tb, liftH fL h, p.1, fE te ++ p.2)
def LW (fB fL fE : Trace → Trace) (T : ℕ) (S : List Trace) (t : Trace) : List Trace :=
  (List.range (T + 2)).map fun i =>
    if i = 0 then fB (S.getD 0 []) else if i = T + 1 then fE (S.getD (T + 1) []) ++ t
    else fL (S.getD i [])
noncomputable def SimW (Sim : ℕ → PMF (List Trace)) (ν : PMF Trace) (fB fL fE : Trace → Trace) :
    ℕ → PMF (List Trace) := fun T => (Sim T).bind fun S => ν.map (LW fB fL fE T S)
theorem LW_getD (fB fL fE : Trace → Trace) (T : ℕ) (S : List Trace) (t : Trace) (i : ℕ)
    (hi : i < T + 2) : (LW fB fL fE T S t).getD i [] =
      if i = 0 then fB (S.getD 0 []) else if i = T + 1 then fE (S.getD (T + 1) []) ++ t
      else fL (S.getD i []) := by
  simp [LW, List.getD_eq_getElem?_getD, hi]
theorem idealLookups_lift (fL : Trace → Trace) (a : OblivHT.Adversary w n) (S SW : ℕ → Trace)
    (Tt : ℕ) (hS : ∀ i, 1 ≤ i → i ≤ Tt → SW i = fL (S i)) :
    ∀ (T' : ℕ) (h : LHist w), h.length + T' ≤ Tt →
      idealLookups a SW T' (liftH fL h) = liftH fL (idealLookups (aIn fL a) S T' h)
  | 0, h, _ => rfl
  | T' + 1, h, hle => by
    simp only [idealLookups]
    rw [liftH_length, hS (h.length + 1) (by omega) (by omega)]
    rw [← idealLookups_lift fL a S SW Tt hS T' _ (by simp; omega), liftH_append]
    rfl
theorem bind_eq_of_supp {α β : Type*} (p : PMF α) (G : α → PMF β) (E : PMF β)
    (h : ∀ x ∈ p.support, G x = E) : p.bind G = E := by
  ext b
  rw [PMF.bind_apply]
  calc ∑' x, p x * G x b = ∑' x, p x * E b := tsum_congr fun x => by
        by_cases hx : x ∈ p.support
        · rw [h x hx]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hx, zero_mul, zero_mul]
    _ = E b := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem bind_map' {α β γ : Type*} (p : PMF α) (f : α → β) (q : β → PMF γ) :
    (p.map f).bind q = p.bind fun a => q (f a) := PMF.bind_map p f q
theorem unvisited_comp {m : ℕ} (S : Fin m → Elem w) (Q : List (Option (Word w)))
    (σ : Equiv.Perm (Fin m)) : unvisited (S ∘ ⇑σ) Q = unvisited S Q ∘ ⇑σ := by
  funext j; rfl
theorem unvisited_placeArr {m : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : Fin m → Option (Fin n)) : unvisited (placeArr I f) Q = placeArr (unvisited I Q) f := by
  funext j
  simp only [unvisited, placeArr]
  rcases f j with _ | i
  · rfl
  · rfl
theorem sameReals_ideal {m : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : Fin m → Option (Fin n)) (hf : ∀ p q i, f p = some i → f q = some i → p = q)
    (A : Fin n → Elem w) (hA1 : ∀ i, Placed f i → A i = none)
    (hA2 : ∀ i, ¬ Placed f i → A i = unvisited I Q i) :
    SameReals (unvisited I Q) A (unvisited (placeArr I f) Q) := by
  classical
  intro e
  set C := unvisited I Q
  rw [unvisited_placeArr]
  rw [← Finset.card_filter_add_card_filter_not (fun i => Placed f i)]
  rw [add_comm]
  congr 1
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : Placed f i
    · rw [hA1 i hp]; simp [hp]
    · rw [hA2 i hp]; simp [hp, C]
  · have hB : ∀ j, placeArr C f j = some e → ∃ i, f j = some i ∧ C i = some e := by
      intro j hj
      unfold placeArr at hj
      revert hj
      rcases f j with _ | i
      · intro hj; simp at hj
      · intro hj; exact ⟨i, rfl, hj⟩
    symm
    refine Finset.card_bij (fun j hj => Classical.choose (hB j (Finset.mem_filter.1 hj).2))
      ?_ ?_ ?_
    · intro j hj
      have hc := Classical.choose_spec (hB j (Finset.mem_filter.1 hj).2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc.2, j, hc.1⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Classical.choose_spec (hB j₁ (Finset.mem_filter.1 hj₁).2)).1
      have h2 := (Classical.choose_spec (hB j₂ (Finset.mem_filter.1 hj₂).2)).1
      rw [heq] at h1
      exact hf _ _ _ h1 h2
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨hCi, j, hj⟩ := hi
      have hjm : j ∈ Finset.univ.filter fun j => placeArr C f j = some e := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold placeArr; rw [hj]; exact hCi
      refine ⟨j, hjm, ?_⟩
      have hc := (Classical.choose_spec (hB j (Finset.mem_filter.1 hjm).2)).1
      exact Option.some.inj (hc.symm.trans hj)
theorem unvisited_append {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (Q : List (Option (Word w))) :
    unvisited (Fin.append S₁ S₂) Q = Fin.append (unvisited S₁ Q) (unvisited S₂ Q) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [unvisited, Fin.append_left]
  · simp only [unvisited, Fin.append_right]
theorem placeArr_append {m₁ m₂ : ℕ} (I : Fin n → Elem w) (f₁ : Fin m₁ → Option (Fin n))
    (f₂ : Fin m₂ → Option (Fin n)) :
    Fin.append (placeArr I f₁) (placeArr I f₂) = placeArr I (Fin.append f₁ f₂) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [placeArr, Fin.append_left]
  · simp only [placeArr, Fin.append_right]
theorem placed_append {m₁ m₂ : ℕ} (f₁ : Fin m₁ → Option (Fin n)) (f₂ : Fin m₂ → Option (Fin n))
    (i : Fin n) : Placed (Fin.append f₁ f₂) i ↔ Placed f₁ i ∨ Placed f₂ i := by
  constructor
  · rintro ⟨p, hp⟩
    revert hp
    refine Fin.addCases (fun j => ?_) (fun j => ?_) p
    · intro hp; rw [Fin.append_left] at hp; exact Or.inl ⟨j, hp⟩
    · intro hp; rw [Fin.append_right] at hp; exact Or.inr ⟨j, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨Fin.castAdd m₂ p, by rw [Fin.append_left]; exact hp⟩
    · exact ⟨Fin.natAdd m₁ p, by rw [Fin.append_right]; exact hp⟩
theorem inj_append {m₁ m₂ : ℕ} (f₁ : Fin m₁ → Option (Fin n)) (f₂ : Fin m₂ → Option (Fin n))
    (h1 : ∀ p q i, f₁ p = some i → f₁ q = some i → p = q)
    (h2 : ∀ p q i, f₂ p = some i → f₂ q = some i → p = q)
    (h3 : ∀ p q i, f₁ p = some i → f₂ q = some i → False) :
    ∀ p q i, Fin.append f₁ f₂ p = some i → Fin.append f₁ f₂ q = some i → p = q := by
  intro p q i
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;>
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro hp hq
  · rw [h1 _ _ _ hp hq]
  · exact (h3 _ _ _ hp hq).elim
  · exact (h3 _ _ _ hq hp).elim
  · rw [h2 _ _ _ hp hq]
theorem ideal_eq {m₁ m₂ : ℕ} (fB fL fE : Trace → Trace)
    (Mg : (Fin n → Elem w) → (Fin (m₁ + m₂) → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (ν : PMF Trace)
    (hMg : MergeOK2 Mg ν) (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂)
    (hκ : KernelOK κ) (a : OblivHT.Adversary w n) (T : ℕ) :
    (idealExpX m₁ m₂ Sim κ (aIn fL a) T).bind (Gk fB fL fE Mg a) =
      OblivHT.idealExp (SimW Sim ν fB fL fE) a T := by
  unfold idealExpX OblivHT.idealExp SimW
  rw [PMF.bind_bind, PMF.bind_bind]
  congr 1; funext S
  rw [PMF.bind_map]
  dsimp only
  have hW : ∀ t, idealLookups a (fun i => (LW fB fL fE T S t).getD i []) T [] =
      liftH fL (idealLookups (aIn fL a) (fun i => S.getD i []) T []) := by
    intro t
    exact idealLookups_lift fL a (fun i => S.getD i []) (fun i => (LW fB fL fE T S t).getD i []) T
      (fun i h1 h2 => by rw [LW_getD _ _ _ _ _ _ _ (by omega), if_neg (by omega),
        if_neg (by omega)]) T [] (by simp)
  have h0 : ∀ t, (LW fB fL fE T S t).getD 0 [] = fB (S.getD 0 []) := fun t => by
    rw [LW_getD _ _ _ _ _ _ _ (by omega), if_pos rfl]
  have hT : ∀ t, (LW fB fL fE T S t).getD (T + 1) [] = fE (S.getD (T + 1) []) ++ t := fun t => by
    rw [LW_getD _ _ _ _ _ _ _ (by omega), if_neg (by omega), if_pos rfl]
  have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a :
      PMF (Fin n → Fin n)) = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun a : Equiv.Perm (Fin n) => ⇑a) := PMF.bind_pure_comp _ _
  simp only [hc, PMF.bind_bind, bind_map', Gk, PMF.bind_const, unvisited_comp,
    PMF.map_comp, unvisited_append]
  refine bind_eq_of_supp _ _ _ (fun f hf => ?_)
  obtain ⟨k1, k2, k3, -, -⟩ := hκ _ _ _ _ f hf
  simp only [← PMF.map_bind]
  rw [hMg _ (unvisited a.input (queried (aIn fL a)
    (idealLookups (aIn fL a) (fun i => S.getD i []) T []))) _ _ ?hSR]
  · rw [PMF.map_bind]
    congr 1; funext t
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext σ
    simp only [Function.comp_apply]
    rw [h0 t, hT t, hW t, ← queried_aIn]
  · rw [← unvisited_append, placeArr_append]
    exact sameReals_ideal _ _ _ (inj_append f.1 f.2 k1 k2 k3) _
      (fun i hp => if_pos ((placed_append _ _ i).1 hp))
      (fun i hp => if_neg (fun h => hp ((placed_append _ _ i).2 h)))
abbrev fmRule (w m₁ m₂ : ℕ) : AnsF w m₁ m₂ := fun S₁ S₂ => fmAnswer (Fin.append S₁ S₂)
theorem secure_of_spec {K' m₁ m₂ : ℕ} {W : Machine w K'} {M : Machine w K} {fW f : ℕ} {ε : ℝ}
    (fB fL fE : Trace → Trace)
    (Mg : (Fin n → Elem w) → (Fin (m₁ + m₂) → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (ν : PMF Trace) (hMg : MergeOK2 Mg ν)
    (hW : ∀ (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)),
      realWith W fW O a T π =
        (realWithG m₁ m₂ (fmRule w m₁ m₂) M f O (aIn fL a) T π).bind (Gk fB fL fE Mg a))
    (hX : HTSecureX n m₁ m₂ M f ε) : HTSecure n W fW ε := by
  obtain ⟨Sim, κ, hκ, hsec⟩ := hX
  refine ⟨SimW Sim ν fB fL fE, fun a T ha => ?_⟩
  have hreal : OblivHT.realExp W fW a T =
      (realExpG m₁ m₂ (fmRule w m₁ m₂) M f (aIn fL a) T).bind (Gk fB fL fE Mg a) := by
    unfold OblivHT.realExp realExpG
    simp only [hW, PMF.bind_bind]
  rw [hreal, ← ideal_eq fB fL fE Mg ν hMg Sim κ hκ a T]
  apply close_bind
  have h1 := hsec (aIn fL a) T (valid_aIn fL a ha)
  rw [realExpX_eq] at h1
  have hI : DistinctKeys (aIn fL a).input := ha.1
  refine close_of_agree (fun x => NoDupS x.2.1 ∧ NoDupS x.2.2.1)
    (fun x hx => realExpG_agree _ _ _ _ _ _ x (by rw [combAnswer_eq_fm hx.1 hx.2])) ?_ ?_ h1
  · refine (PMF.apply_eq_zero_iff _ _).2 fun hm => ?_
    obtain ⟨x, hx, -⟩ := idealX_supp Sim κ hκ _ hI T _ hm
    cases hx
  · intro x hx
    refine (PMF.apply_eq_zero_iff _ _).2 fun hm => ?_
    obtain ⟨x', hx', hnd, hnd2⟩ := idealX_supp Sim κ hκ _ hI T _ hm
    cases hx'
    exact hx ⟨hnd, hnd2⟩
end WrapC
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w n K K' : ℕ}
theorem mg_mg (A D : ℕ) (mem' m m2 : Mem w) : mg A D (mg A D mem' m) m2 = mg A D mem' m2 := by
  funext a; simp only [mg]; split_ifs <;> first | rfl | omega
variable (hK : K ≤ K')
theorem loadArr_comp_sh (A D : ℕ) (hA : 3 * n ≤ A) (J : Fin n → Elem w) :
    loadArr J ∘ sh A D = loadArr J := by
  funext a; simp only [Function.comp, sh]
  split_ifs with h
  · rfl
  · simp only [loadArr]; rw [dif_neg (by omega), dif_neg (by omega)]
theorem readArr_mg (A D : ℕ) (hA : 3 * n ≤ A) (mem' mm : Mem w) :
    readArr n (mg A D mem' mm) = readArr n mm := by
  funext i; simp only [readArr]; congr 1; funext j
  simp only [mg]; rw [if_pos (by have := i.isLt; have := j.isLt; omega)]
end CombX.Wrap
end
section
namespace OblivRAMLib.ScanHT
open OblivRAM OblivHT
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 1021
def iP : Fin (1021 + 3) := 3
def iI : Fin (1021 + 3) := 4
def iV0 : Fin (1021 + 3) := 5
def iV1 : Fin (1021 + 3) := 6
def iV2 : Fin (1021 + 3) := 7
def iF : Fin (1021 + 3) := 8
def iA : Fin (1021 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def two (w : ℕ) : Word w := Word.ofNat w 2
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatX4 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
def rd (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
def scanHT (w n : ℕ) : Machine w 1021 where
  step r :=
    if r 2 = two w then .halt
    else if r 0 = one w then
      if (r iP).val = 0 then
        if (r iI).val < n then .read (3 * (r iI).val) (rd r iV0 1)
        else .sample 1 Nat.one_pos (fun _ => finL r)
      else if (r iP).val = 1 then .read (3 * (r iI).val + 1) (rd r iV1 2)
      else if (r iP).val = 2 then .read (3 * (r iI).val + 2) (rd r iV2 3)
      else .write (3 * (r iI).val) (if mt r then Word.zero w else r iV0) (afterW r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w))
def elemTrace (i : ℕ) : Trace := [(false, 3 * i), (false, 3 * i + 1), (false, 3 * i + 2), (true, 3 * i)]
def scanTr (n : ℕ) : Trace := (List.range n).flatMap elemTrace
theorem scanTr_length (n : ℕ) : (scanTr n).length = 4 * n := by
  unfold scanTr
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, elemTrace] at ih ⊢; omega
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]
section words
variable (hw : 2 ≤ w)
include hw
theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_zero' : two w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_one : two w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem lookupCmd_2_ne_two (kq : Option (Word w)) : lookupCmd kq 2 ≠ two w := by
  cases kq with
  | none => simp only [lookupCmd]; exact fun h => two_ne_zero' hw (by simpa using h.symm)
  | some k => simp only [lookupCmd]; exact fun h => two_ne_one hw (by simpa [one] using h.symm)
theorem lookupCmd_0 (kq : Option (Word w)) : lookupCmd kq 0 = one w := by
  cases kq <;> simp [lookupCmd, one]
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]
end words
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))
def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)
theorem low_ne {i : Fin (1021 + 3)} (hi : i.val < 3) (j : Fin (1021 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (x : Fin (1021 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (1021 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
section loop
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn
theorem setIn_low' (i : Fin (1021 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]
theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (1021 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (1021 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]
end loop
section steps
variable {n : ℕ} (r : Rg w)
theorem step_halt (h2 : r 2 = two w) : (scanHT w n).step r = .halt := by simp [scanHT, h2]
theorem step_other (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w)) := by
  simp [scanHT, h2, h0]
variable (h2 : r 2 ≠ two w) (h0 : r 0 = one w)
include h2 h0
theorem step_r0 (hP : (r iP).val = 0) (hlt : (r iI).val < n) :
    (scanHT w n).step r = .read (3 * (r iI).val) (rd r iV0 1) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_pos hlt]
theorem step_fin (hP : (r iP).val = 0) (hlt : ¬ (r iI).val < n) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => finL r) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_neg hlt]
theorem step_r1 (hP : (r iP).val = 1) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 1) (rd r iV1 2) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_pos hP, hI]
theorem step_r2 (hP : (r iP).val = 2) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 2) (rd r iV2 3) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_pos hP, hI]
theorem step_w (hP : (r iP).val = 3) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .write (3 * i) (if mt r then Word.zero w else r iV0) (afterW r) := by
  simp only [scanHT]
  rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), hI]
end steps
@[simp] theorem rd_P (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
theorem rd_I (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (hi : i ≠ iI) :
    rd r i p v iI = r iI := by
  simp only [rd]; rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_of_ne hi.symm]
section lookup
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
theorem body_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < n)
    (h2 : p.1 2 ≠ two w) (h0 : p.1 0 = one w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanHT w n) O p.1 p.2 (body p).1 (body p).2 (elemTrace j) 4 := by
  set i := (p.1 iI).val with hi
  set r1 := rd p.1 iV0 1 (p.2 (3 * i))
  set r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  set r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  have hPv : (p.1 iP).val = 0 := by rw [hP]; rfl
  have s1 := step_r0 p.1 h2 h0 (n := n) hPv (by omega)
  have l1 : ∀ x : Fin (1021 + 3), x.val < 3 → r1 x = p.1 x := fun x hx => rd_low _ _ _ _ x hx (by simp [iV0])
  have l2 : ∀ x : Fin (1021 + 3), x.val < 3 → r2 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV1])).trans (l1 x hx)
  have l3 : ∀ x : Fin (1021 + 3), x.val < 3 → r3 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV2])).trans (l2 x hx)
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have s2 := step_r1 r1 (by rw [l1 2 (by decide)]; exact h2) (by rw [l1 0 (by decide)]; exact h0)
    (n := n) (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]) i I1
  have s3 := step_r2 r2 (by rw [l2 2 (by decide)]; exact h2) (by rw [l2 0 (by decide)]; exact h0)
    (n := n) (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]) i I2
  have s4 := step_w r3 (by rw [l3 2 (by decide)]; exact h2) (by rw [l3 0 (by decide)]; exact h0)
    (n := n) (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]) i I3
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [elemTrace]; omega) rfl
theorem lookup_run (O : Oracle w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
    (X U : Fin n → Elem w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hm : MemInv X U m) (hs : Sub U X) :
    ∃ r' m', (scanHT w n).run O (4 * n + 2) (setIn r (lookupCmd kq)) m =
        PMF.pure (some (r', m', scanTr n)) ∧
      r' iP = Word.zero w ∧ r' iI = Word.zero w ∧ r' iF = Word.zero w ∧
      MemInv X (U' kq U) m' ∧
      (answer r' = none ↔ ¬ ∃ i, Mt kq U i) ∧
      (∀ a, answer r' = some a → ∃ i k, kq = some k ∧ U i = some (k, a)) := by
  have hinv := inv hw hn kq r m X U hP hI hF hm hs
  set rs := setIn r (lookupCmd kq)
  have hrs2 : rs 2 ≠ two w := by
    simp only [rs]; rw [setIn_low' hw hn kq r 2 (by decide)]; exact lookupCmd_2_ne_two hw kq
  have hrs0 : rs 0 = one w := by simp only [rs]; rw [setIn_low' hw hn kq r 0 (by decide)]; exact lookupCmd_0 hw kq
  have hloop := DetExec.iter (M := scanHT w n) (O := O) (fun j => (st (rs, m) j).1)
    (fun j => (st (rs, m) j).2) elemTrace 4 n (fun j hj => by
      obtain ⟨h0, hP', hI', -⟩ := hinv j hj.le
      exact body_exec hw hn O (st (rs, m) j) j hj (by rw [h0 2 (by decide)]; exact hrs2)
        (by rw [h0 0 (by decide)]; exact hrs0) hP' (by rw [hI']; exact ofNat_val (by omega)))
  obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := hinv n le_rfl
  set pn := st (rs, m) n
  have hfin := step_fin (n := n) pn.1 (by rw [h0 2 (by decide)]; exact hrs2)
    (by rw [h0 0 (by decide)]; exact hrs0) (by rw [hP']; rfl)
    (by rw [hI', ofNat_val hn]; exact lt_irrefl n)
  have hhalt : (scanHT w n).step (finL pn.1) = .halt := step_halt _ (by simp [finL, iP, iI, iF])
  have hex := (hloop.trans (DetExec.skip hfin (DetExec.refl _ _)))
  refine ⟨finL pn.1, pn.2, hex.run_eq hhalt _ (by omega) |>.trans (by simp [scanTr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmf i, if_pos i.isLt]
    · rw [hmo _ (by omega)]; exact (hm i).2.1
    · rw [hmo _ (by omega)]; exact (hm i).2.2
  · have hans : answer (finL pn.1) = if pn.1 iF = one w then some (pn.1 iA) else none := by
      unfold answer
      have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
        simp [finL, iP, iI, iF]
      have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
      rw [e0, e1]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd h2.symm (one_ne_zero' hw)
      · rfl
    rw [hans]
    by_cases h : pn.1 iF = one w
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_not]
      obtain ⟨i, -, hi⟩ := hFiff.mp h; exact ⟨i, hi⟩
    · rw [if_neg h]; simp only [true_iff]
      rintro ⟨i, hi⟩; exact h (hFiff.mpr ⟨i, i.isLt, hi⟩)
  · intro a ha
    have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
      simp [finL, iP, iI, iF]
    have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
    unfold answer at ha
    rw [e0, e1] at ha
    by_cases h : pn.1 iF = one w
    · rw [if_pos h] at ha
      have hone : one w = Word.ofNat w 1 := rfl
      rw [if_pos hone] at ha
      obtain ⟨i, -, k, hk, hU⟩ := hFA h
      exact ⟨i, k, hk, (Option.some.inj ha) ▸ hU⟩
    · rw [if_neg h, if_neg (fun h' => one_ne_zero' hw h'.symm)] at ha
      cases ha
end lookup
section func
variable {n : ℕ}
theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem unvisited_none_or (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) :
    unvisited I Q i = none ∨ unvisited I Q i = I i := by
  classical
  unfold unvisited
  rcases I i with _ | ⟨k', v'⟩
  · simp
  · simp only; split_ifs <;> simp
theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp
theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp
theorem U'_unvisited (I : Fin n → Elem w) (Q : List (Option (Word w))) (π : Equiv.Perm (Fin n))
    (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q) :
    U' kq (unvisited I Q ∘ π) = unvisited I (Q ++ [kq]) ∘ π := by
  classical
  funext i
  simp only [U', Function.comp]
  have hM : Mt kq (unvisited I Q ∘ π) i ↔ ∃ k v, kq = some k ∧ I (π i) = some (k, v) := by
    unfold Mt; simp only [Function.comp, unvisited_some]
    constructor
    · rintro ⟨k, v, hk, h, -⟩; exact ⟨k, v, hk, h⟩
    · rintro ⟨k, v, hk, h⟩; exact ⟨k, v, hk, h, hkq k hk⟩
  by_cases hm : Mt kq (unvisited I Q ∘ π) i
  · rw [if_pos hm]
    obtain ⟨k, v, rfl, h⟩ := hM.mp hm
    unfold unvisited; rw [h]; simp
  · rw [if_neg hm]
    unfold unvisited
    rcases h : I (π i) with _ | ⟨k', v'⟩
    · rfl
    · simp only [List.mem_append, List.mem_singleton]
      have : ¬ some k' = kq := by
        rintro rfl; exact hm (hM.mpr ⟨k', v', rfl, h⟩)
      by_cases hq : some k' ∈ Q
      · simp [hq]
      · simp [hq, this]
theorem answer_eq (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q)
    (ans : Option (Word w))
    (h1 : ans = none ↔ ¬ ∃ i, Mt kq (unvisited I Q ∘ π) i)
    (h2 : ∀ x, ans = some x → ∃ i k, kq = some k ∧ (unvisited I Q ∘ π) i = some (k, x)) :
    ans = idealAnswer I kq := by
  classical
  cases kq with
  | none =>
    simp only [idealAnswer]
    apply h1.mpr
    rintro ⟨i, k, v, hk, -⟩; cases hk
  | some k =>
    simp only [idealAnswer]
    split_ifs with hex
    · have hc := Classical.choose_spec (Classical.choose_spec hex)
      have hne : ans ≠ none := by
        intro hn
        apply h1.mp hn
        obtain ⟨j, v, hj⟩ := hex
        refine ⟨π.symm j, k, v, rfl, ?_⟩
        simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
        exact ⟨hj, hkq k rfl⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, k', hk', hU⟩ := h2 x hx
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      have := hI _ _ _ _ _ hU.1 hc
      have hU1 := hU.1
      rw [this, hc] at hU1
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hU1
      rw [hx, hU1]
    · apply h1.mpr
      rintro ⟨i, k', v, hk', hU⟩
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      exact hex ⟨π i, v, hU.1⟩
end func
section exp
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
def RegInv (r : Rg w) : Prop := r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w
theorem other_run (O : Oracle w) (r : Rg w) (m : Mem w) (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).run O (4 * n + 2) r m = PMF.pure (some (Function.update r 2 (two w), m, [])) :=
  (DetExec.skip (step_other r h2 h0) (DetExec.refl _ _)).run_eq
    (step_halt _ (by simp)) _ (by omega)
theorem build_run (O : Oracle w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn (fun _ => Word.zero w) buildCmd) m =
      PMF.pure (some (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp only [setIn, buildCmd]; simp; exact (two_ne_zero' hw).symm
  · simp only [setIn, buildCmd]; simp; exact (one_ne_zero' hw).symm
theorem build_regInv : RegInv (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setIn, iP, iI, iF]
theorem extract_run (O : Oracle w) (r : Rg w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn r extractCmd) m =
      PMF.pure (some (Function.update (setIn r extractCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp [setIn, extractCmd]; exact (two_ne_zero' hw).symm
  · simp [setIn, extractCmd, one]
    exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem readArr_eq (X U : Fin n → Elem w) (m : Mem w) (hm : MemInv X U m) (hs : Sub U X) :
    readArr n m = U := by
  funext i
  have h0 : m (3 * i + ((0 : Fin 3) : ℕ)) = encElem (U i) 0 := by simpa using (hm i).1
  have h1 : m (3 * i + ((1 : Fin 3) : ℕ)) = encElem (X i) 1 := by simpa using (hm i).2.1
  have h2 : m (3 * i + ((2 : Fin 3) : ℕ)) = encElem (X i) 2 := by simpa using (hm i).2.2
  unfold readArr decElem
  dsimp only
  simp only [h0, h1, h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := fun h => one_ne_zero' hw h.symm
  rcases hs i with h | h
  · rw [h]; simp [encElem, hz]
  · rcases hU : U i with _ | ⟨k, v⟩
    · simp [encElem, hz]
    · rw [hU] at h; rw [← h]; simp [encElem]
theorem loadArr_inv (X : Fin n → Elem w) : MemInv X X (loadArr X) := by
  intro i
  have hi := i.isLt
  have key : ∀ j (hj : j < 3), loadArr X (3 * i + j) = encElem (X i) ⟨j, hj⟩ := by
    intro j hj
    simp only [loadArr]
    rw [dif_pos (by omega)]
    have e1 : (⟨(3 * i + j) / 3, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    have e2 : (⟨(3 * i + j) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨j, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩
theorem lookups_gen (O : Oracle w) (a : OblivHT.Adversary w n) (X : Fin n → Elem w) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w) (U : Fin n → Elem w),
      RegInv r → MemInv X U m → Sub U X →
      ∃ r' m' L, realLookups (scanHT w n) (4 * n + 2) O a T r m h = PMF.pure (some (r', m', h ++ L)) ∧
        L.length = T ∧ (∀ x ∈ L, x.2 = scanTr n) := by
  intro T
  induction T with
  | zero => intro r m h U _ _ _; exact ⟨r, m, [], by simp [realLookups], rfl, by simp⟩
  | succ T ih =>
    intro r m h U ⟨hP, hI, hF⟩ hm hs
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, -, -⟩ :=
      lookup_run hw hn O (a.next h) r m X U hP hI hF hm hs
    have hs1 : Sub (U' (a.next h) U) X := by
      intro i; unfold U'; split_ifs
      · left; rfl
      · exact hs i
    obtain ⟨r2, m2, L, hL, hlen, htr⟩ := ih r1 m1 _ _ ⟨hP1, hI1, hF1⟩ hm1 hs1
    refine ⟨r2, m2, (answer r1, scanTr n) :: L, ?_, by simp [hlen], ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hL]; simp
    · intro x hx; simp at hx; rcases hx with rfl | hx
      · rfl
      · exact htr x hx
theorem lookups_valid (O : Oracle w) (a : OblivHT.Adversary w n) (ha : Valid a)
    (π : Equiv.Perm (Fin n)) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w),
      RegInv r → MemInv (a.input ∘ π) (unvisited a.input (queried a h) ∘ π) m →
      ∃ r' m', realLookups (scanHT w n) (4 * n + 2) O a T r m h =
          PMF.pure (some (r', m', idealLookups a (fun _ => scanTr n) T h)) ∧
        MemInv (a.input ∘ π)
          (unvisited a.input (queried a (idealLookups a (fun _ => scanTr n) T h)) ∘ π) m' := by
  intro T
  induction T with
  | zero => intro r m h _ hm; exact ⟨r, m, by simp [realLookups, idealLookups], hm⟩
  | succ T ih =>
    intro r m h ⟨hP, hI, hF⟩ hm
    have hs : Sub (unvisited a.input (queried a h) ∘ π) (a.input ∘ π) :=
      fun i => unvisited_none_or _ _ _
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, hA1, hA2⟩ :=
      lookup_run hw hn O (a.next h) r m _ _ hP hI hF hm hs
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    have hans := answer_eq a.input ha.1 (queried a h) π (a.next h) hkq _ hA1 hA2
    rw [U'_unvisited _ _ _ _ hkq] at hm1
    set x := (idealAnswer a.input (a.next h), scanTr n)
    have hq : queried a (h ++ [x]) = queried a h ++ [a.next h] := queried_snoc a h x
    rw [← hq] at hm1
    obtain ⟨r2, m2, hL, hm2⟩ := ih r1 m1 (h ++ [x]) ⟨hP1, hI1, hF1⟩ hm1
    refine ⟨r2, m2, ?_, ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hans]; exact hL
    · exact hm2
end exp
theorem idealLookups_congr {n : ℕ} (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (h : LHist w),
      (∀ i, h.length < i → i ≤ h.length + T → S i = S' i) →
        idealLookups a S T h = idealLookups a S' T h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' h hS
    simp only [idealLookups]
    rw [hS (h.length + 1) (by omega) (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)
theorem simList_getD (x : Trace) (T i : ℕ) :
    (([] : Trace) :: (List.replicate T x ++ [[]])).getD i [] =
      if i = 0 then [] else if i ≤ T then x else [] := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases h : i < T
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h, show i + 1 ≤ T by omega]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_replicate]
      rcases Nat.lt_or_ge (i - T) 1 with h' | h'
      · have : i - T = 0 := by omega
        rw [this]; simp [show ¬ i + 1 ≤ T by omega]
      · simp [List.getD_eq_getElem?_getD, show ¬ i + 1 ≤ T by omega]
theorem scan_ht (w n : ℕ) (hw : 2 ≤ w) (hn : n < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ), HTCost n M fuel 0 (4 * n) 0 ∧ HTSecure n M fuel 0 := by
  refine ⟨scanHT w n, 4 * n + 2, ?_, ?_⟩
  · intro O a T π x hx
    obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
      (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) (loadArr (a.input ∘ π)) []
      (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _) (fun i => Or.inr rfl)
    simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [Option.some.injEq] at hx
    subst hx
    refine ⟨by simp, fun p hp => ?_, by simp⟩
    simp only [List.nil_append] at hp
    rw [htr p hp, scanTr_length]; push_cast; rfl
  · refine ⟨fun T => PMF.pure ([] :: (List.replicate T (scanTr n) ++ [[]])), fun a T ha => ?_⟩
    set H := idealLookups a (fun _ => scanTr n) T []
    have hreal : ∀ O π, realWith (scanHT w n) (4 * n + 2) O a T π =
        PMF.pure (some ([], H, unvisited a.input (queried a H) ∘ π, [])) := by
      intro O π
      have h0 : MemInv (a.input ∘ π) (unvisited a.input (queried a []) ∘ π) (loadArr (a.input ∘ π)) := by
        have : queried a ([] : LHist w) = [] := rfl
        rw [this, unvisited_nil]; exact loadArr_inv hw hn _
      obtain ⟨r2, m2, hL, hm2⟩ := lookups_valid hw hn O a ha π T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) _ [] (build_regInv hw hn) h0
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map]
      rw [readArr_eq hw hn _ _ m2 hm2 (fun i => unvisited_none_or _ _ _)]
    apply OblivRAMLib.close_of_eq _ le_rfl
    simp only [OblivHT.realExp, hreal, OblivHT.idealExp, PMF.pure_bind]
    rw [PMF.bind_const]
    have hS : idealLookups a (fun i => (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD i []) T [] = H := by
      apply idealLookups_congr
      intro i hi1 hi2
      simp at hi1 hi2
      rw [simList_getD, if_neg (by omega), if_pos hi2]
    have g0 : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD 0 [] = [] := by simp
    have gT : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD (T + 1) [] = [] := by
      rw [simList_getD, if_neg (by omega), if_neg (by omega)]
    rw [hS, g0, gT]
    have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a : PMF (Fin n → Fin n)) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun a : Equiv.Perm (Fin n) => ⇑a) :=
      PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp]
    exact PMF.bind_pure_comp _ _
end OblivRAMLib.ScanHT
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
section ext
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w) (hpE : P.pE < 2 ^ w * 2 ^ w)
  (hlen : P.cM.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity P.cM 512)
  (hm : OblivCircuit.Circuit.MaxSample P.cM (2 ^ w)) (h2k : ∀ g ∈ P.cM, 2 * g.k + 2 < 2 ^ w)
include hw hpE hlen hk hm h2k in
theorem extract_run (rW : R1 w) (ri : Regs w 990) (hR : RelR rW ri) (memW : Mem w) (f : ℕ) :
    (W P M).run O (P.pE + 2 + (f + (CCo P.cM + 2))) (setIn rW extractCmd) memW =
      (M.run O f (setIn ri extractCmd) (memW ∘ sh P.A P.D)).bind fun
        | none => PMF.pure none
        | some (_, mi', te) => (RunD P.cM (mg P.A P.D memW mi')).map fun M' =>
            some (finKeep (PerfORAM.EmbedR.setIdx mergeSt P.cM.length), M', shT P.A P.D te ++ PerfORAM.EmbedR.circTrace P.cM) := by
  set r := setIn rW extractCmd with hr
  have hc : ∀ i : Fin (1021 + 3), 993 ≤ i.val → r i = Word.zero w := setIn_ctl rW ri hR _
  have h0 : (r iPh).val = 0 := by rw [hc iPh (by decide)]; rfl
  have h2 : r 2 ≠ wv w 4 := by
    show Word.zero w ≠ wv w 4
    rw [zero_eq_wv]; exact wv_inj hw (by norm_num) (by norm_num) (by norm_num)
  have hk2 : kOf r = 2 := by
    have e : r 0 = wv w 2 := rfl
    have n0 : wv w 2 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
    have n1 : wv w 2 ≠ wv w 1 := wv_inj hw (by norm_num) (by norm_num) (by norm_num)
    simp [kOf, e, n0, n1]
  have hpad : padOf P (kOf r) = P.pE := by simp [padOf, hk2]
  have hpre := pre_det P M O hw r memW h0 h2 (by rw [hpad]; exact hpE)
  rw [hpad] at hpre
  set rIn := padEnd P r with hrIn
  have hph : (rIn iPh).val = 2 := by rw [hrIn, padEnd_ph hw, hk2]; rfl
  have hkd : (rIn iKd).val = 2 := by
    rw [hrIn, padEnd_kd, hk2]; exact wv_val (lt_pw hw (by norm_num))
  have hret : ∀ r', InC rIn r' → retF r' = mergeSt := by
    intro r' h'
    have : (r' iKd).val = 2 := by rw [h' iKd (by decide)]; exact hkd
    unfold retF; rw [if_neg (by omega), if_neg (by omega)]
  have hpm := fun mem => post_merge P M O hlen hk hm h2k hw mem
  have hpost0 : ∀ r' mem, InC rIn r' → ∀ g, g < CCo P.cM + 2 → (W P M).run O g (retF r') mem = PMF.pure none :=
    fun r' mem h' g hg => by rw [hret r' h']; exact (hpm mem).2.1 g hg
  have hpost1 : ∀ r' mem, InC rIn r' → ∀ e, (W P M).run O (CCo P.cM + 2 + e) (retF r') mem =
      (W P M).run O (CCo P.cM + 2) (retF r') mem :=
    fun r' mem h' e => by rw [hret r' h']; exact (hpm mem).2.2 e
  rw [hpre.run_prefix, prependOut_nil, PMF.map_id, inner_sim P M O _ rIn hph hpost0 hpost1 f memW,
    hrIn, rd_padEnd, rd_setIn_rel hR]
  congr 1
  funext o
  rcases o with _ | ⟨ri', mi', te⟩
  · rfl
  · simp only [contI]
    rw [hret _ (inC_ext (inC_self _) ri'), (hpm _).1, PMF.map_comp]
    rfl
end ext
theorem privM_dec (hw : 3 ≤ w) (A D m : ℕ) (hD : 3 * m ≤ D) (S : Fin m → Elem w)
    (Q : List (Option (Word w))) (mi : Mem w) :
    readArrAt A m (mg A D (privM A m S Q) mi) = unvisited S Q := by
  funext i
  have hi := i.isLt
  have e : (fun j : Fin 3 => mg A D (privM A m S Q) mi (A + 3 * i.val + j.val)) = slotEnc (S i) Q := by
    funext j; rw [priv_read A D m hD S Q mi i.val j.val hi j.isLt]
  have h1 : wv w 1 ≠ Word.zero w := wv_ne_zero hw (by norm_num) (by norm_num)
  have h21 : wv w 2 ≠ wv w 1 := wv_inj hw (by norm_num) (by norm_num) (by norm_num)
  show decElem (fun j : Fin 3 => mg A D (privM A m S Q) mi (A + 3 * i.val + j.val)) = _
  rw [e]
  unfold unvisited
  rcases S i with _ | ⟨k, v⟩
  · have hz1 : ¬ (Word.zero w = Word.ofNat w 1) := fun h => h1 h.symm
    simp only [slotEnc, decElem]
    simp [hz1]
  · simp only [slotEnc, decElem]
    by_cases hq : some k ∈ Q
    · simp [hq]; exact h21
    · simp [hq, wv]
section sim
variable (P : WP w) (M : Machine w 990) (O : Oracle w) (hw : 3 ≤ w)
  (hD : 3 * P.m ≤ P.D) (hm : P.m < 2 ^ w) (hpL : P.pL < 2 ^ w * 2 ^ w)
  (f : ℕ) (fL : Trace → Trace) (hfL : ∀ t, fL t = loopTr P.A P.A P.m ++ shT P.A P.D t)
include hw hD hm hpL hfL in
theorem lookups_sim {n : ℕ} (a : OblivHT.Adversary w n) (S : Fin P.m → Elem w)
    {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (hm1 : P.m1 ≤ P.m)
    (hS1 : ∀ k, (findKey S₁ k).isSome = (firstMatch (fun i : Fin P.m1 => S (Fin.castLE hm1 i)) k).isSome)
    (hS12 : ∀ k, (firstMatch S k).isSome = ((findKey S₁ k).isSome || (findKey S₂ k).isSome))
    {β : Type} (KW : Option (R1 w × Mem w × LHist w) → PMF β)
    (KI : Option (Regs w 990 × Mem w × LHist w) → PMF β) (hN : KW none = KI none)
    (hS : ∀ rW' ri' mi' h', RelR rW' ri' →
      KW (some (rW', mg P.A P.D (privM P.A P.m S (queried (aIn fL a) h')) mi', liftH fL h')) =
        KI (some (ri', mi', h'))) :
    ∀ (T : ℕ) (rW : R1 w) (ri : Regs w 990) (mi : Mem w) (hI : LHist w), RelR rW ri →
      (realLookups (W P M) (P.pL + 2 + (6 * P.m + 1) + (f + 1)) O a T rW
          (mg P.A P.D (privM P.A P.m S (queried (aIn fL a) hI)) mi) (liftH fL hI)).bind KW =
        (realLookupsG (fmAnswer S) (lookupCmdX S₁ S₂) M f O (aIn fL a) T ri mi hI).bind KI := by
  intro T
  induction T with
  | zero =>
    intro rW ri mi hI hR
    simp only [realLookups, realLookupsG, PMF.pure_bind]
    exact hS rW ri mi hI hR
  | succ T ih =>
    intro rW ri mi hI hR
    obtain ⟨LR, hLR, hrun⟩ := lookup_run P M O hw hD hm hpL rW ri hR S S₁ S₂ hm1 hS1 hS12 (queried (aIn fL a) hI) mi
      ((aIn fL a).next hI) f
    simp only [realLookups, realLookupsG]
    have hnx : a.next (liftH fL hI) = (aIn fL a).next hI := rfl
    rw [hnx, hrun, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext o
    rcases o with _ | ⟨ri', mi', ti⟩
    · simp only [Function.comp_apply, Option.map_none, PMF.pure_bind]; exact hN
    · simp only [Function.comp_apply, Option.map_some]
      have hq : queried (aIn fL a) (hI ++ [(fmAnswer S ((aIn fL a).next hI) (answer ri'), ti)]) =
          queried (aIn fL a) hI ++ [(aIn fL a).next hI] := OblivRAMLib.ScanHT.queried_snoc _ _ _
      have hl : liftH fL (hI ++ [(fmAnswer S ((aIn fL a).next hI) (answer ri'), ti)]) =
          liftH fL hI ++ [(answer (LR ri'), loopTr P.A P.A P.m ++ shT P.A P.D ti)] := by
        rw [liftH_append, (hLR ri').2]; simp [liftH, hfL]
      have := ih (LR ri') ri' mi' (hI ++ [(fmAnswer S ((aIn fL a).next hI) (answer ri'), ti)]) (hLR ri').1
      rw [hq, hl] at this
      exact this
end sim
end WrapC
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
def red (w j : ℕ) (x : Word w) : Fin (2 ^ j) := ⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def hp0 (k : Word w) : Fin 3 → Word w := ![k, Word.zero w, Word.zero w]
def hp1 (k : Word w) : Fin 3 → Word w := ![k, Word.ofNat w 1, Word.zero w]
def hsh (j : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  (red w j (O (hp0 k)), red w j (O (hp1 k)))
structure Spec (M : Machine w K) (fuel j : ℕ)
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (tb te : Trace)
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ r m, M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
      PMF.pure (some (r, m, tb)) ∧ Rep O (I ∘ π) r m
  lookup : ∀ (O : Oracle w) X r m (k : Word w), Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r (lookupCmd (some k))) m = PMF.pure (some (r', m', LT (hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end OblivRAMLib.TwoChoice
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
theorem pmf_eq_of_const {α : Type*} [Fintype α] (P : α → Prop) (p q : PMF α)
    (hp1 : ∀ a b, P a → P b → p a = p b) (hp0 : ∀ a, ¬ P a → p a = 0)
    (hq1 : ∀ a b, P a → P b → q a = q b) (hq0 : ∀ a, ¬ P a → q a = 0) : p = q := by
  classical
  by_cases hex : ∃ a0, P a0
  · obtain ⟨a0, ha0⟩ := hex
    have sp : ∑ a, p a = ((Finset.univ.filter P).card : ENNReal) * p a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hp1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hp0 a (Finset.mem_filter.mp ha).2)]
      simp
    have sq : ∑ a, q a = ((Finset.univ.filter P).card : ENNReal) * q a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hq1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hq0 a (Finset.mem_filter.mp ha).2)]
      simp
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    have q1 : ∑ a, q a = 1 := by have := q.tsum_coe; rwa [tsum_fintype] at this
    have hc0 : ((Finset.univ.filter P).card : ENNReal) ≠ 0 := by
      have : a0 ∈ Finset.univ.filter P := by simp [ha0]
      exact_mod_cast (Finset.card_pos.mpr ⟨a0, this⟩).ne'
    have hct : ((Finset.univ.filter P).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have e : p a0 = q a0 := by
      have := (sp.symm.trans p1).trans (sq.symm.trans q1).symm
      exact (ENNReal.mul_right_inj hc0 hct).mp this
    ext a
    by_cases ha : P a
    · rw [hp1 a a0 ha ha0, hq1 a a0 ha ha0, e]
    · rw [hp0 a ha, hq0 a ha]
  · push Not at hex
    exfalso
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_eq_zero (fun a _ => hp0 a (hex a))] at p1
    exact zero_ne_one p1
theorem map_apply_inj {α β : Type*} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hf.ne hb, Ne.symm (hf.ne hb)]
theorem map_apply_not_range {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (hb : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.mpr fun a => by simp [Ne.symm (hb a)]
theorem uniform_map_inj_apply {α β : Type*} [Fintype α] [Nonempty α] (f : α → β)
    (hf : Function.Injective f) (a : α) :
    ((PMF.uniformOfFintype α).map f) (f a) = ((Fintype.card α : ENNReal))⁻¹ := by
  rw [map_apply_inj _ f hf, PMF.uniformOfFintype_apply]
noncomputable def seqSub : ℕ → ℕ → PMF (List Bool)
  | 0, _ => PMF.pure []
  | m + 1, c => (PMF.uniformOfFintype (Fin (m + 1))).bind fun x =>
      (seqSub m (if x.val < c then c - 1 else c)).map (fun l => decide (x.val < c) :: l)
def VL (m c : ℕ) (l : List Bool) : Prop := l.length = m ∧ l.count true = c
theorem map_cons_apply {α : Type*} [DecidableEq α] (p : PMF (List α)) (a b : α) (l : List α) :
    (p.map (fun l => a :: l)) (b :: l) = if a = b then p l else 0 := by
  split_ifs with h
  · subst h; exact map_apply_inj p _ (fun x y hxy => List.cons_injective hxy) l
  · exact map_apply_not_range _ _ _ (fun l' e => h (List.cons.inj e).1)
theorem map_cons_nil {α : Type*} (p : PMF (List α)) (a : α) :
    (p.map (fun l => a :: l)) [] = 0 :=
  map_apply_not_range _ _ _ (fun l' e => List.cons_ne_nil _ _ e)
theorem card_lt (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => x.val < c).card = c := by
  rw [Fin.card_filter_val_lt]; omega
theorem card_ge (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => ¬ x.val < c).card = m - c := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun x : Fin m => x.val < c)
  rw [card_lt m c hc] at this; simp only [Finset.card_univ, Fintype.card_fin] at this; omega
instance instFlatX5 (m c : ℕ) (l : List Bool) : Decidable (VL m c l) := by unfold VL; infer_instance
theorem ennreal_key (a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : d * a = b * c) : (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ = (d : ENNReal)⁻¹ := by
  have hc : c ≠ 0 := by
    rintro rfl; simp at h; omega
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have h' : (d : ENNReal) * a = b * c := by exact_mod_cast h
  calc (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ * d
      = ((d : ENNReal) * a) * ((b : ENNReal)⁻¹ * (c : ENNReal)⁻¹) := by ring
    _ = ((b : ENNReal) * (b : ENNReal)⁻¹) * ((c : ENNReal) * (c : ENNReal)⁻¹) := by rw [h']; ring
    _ = 1 := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hb) (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _), one_mul]
theorem seqSub_apply : ∀ (m c : ℕ), c ≤ m → ∀ l : List Bool,
    seqSub m c l = if VL m c l then ((m.choose c : ENNReal))⁻¹ else 0 := by
  intro m
  induction m with
  | zero =>
    intro c hc l
    obtain rfl : c = 0 := by omega
    cases l with
    | nil => simp [seqSub, VL]
    | cons b l => simp [seqSub, VL]
  | succ m ih =>
    intro c hc l
    cases l with
    | nil =>
      simp only [seqSub, PMF.bind_apply, map_cons_nil, mul_zero, tsum_zero]
      simp [VL]
    | cons b l =>
      simp only [seqSub, PMF.bind_apply, map_cons_apply, PMF.uniformOfFintype_apply,
        Fintype.card_fin, tsum_fintype]
      cases b with
      | true =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = true then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if x.val < c then seqSub m (c - 1) l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_lt (m + 1) c hc, nsmul_eq_mul]
        by_cases hc0 : c = 0
        · subst hc0; simp [VL]
        rw [ih (c - 1) (by omega)]
        by_cases hv : VL m (c - 1) l
        · have hv' : VL (m + 1) c (true :: l) := by
            obtain ⟨h1, h2⟩ := hv; refine ⟨by simp [h1], ?_⟩
            rw [List.count_cons_self]; omega
          rw [if_pos hv, if_pos hv']
          have key := Nat.add_one_mul_choose_eq m (c - 1)
          rw [show c - 1 + 1 = c from by omega] at key
          rw [← mul_assoc]
          push_cast
          have := ennreal_key c (m + 1) (m.choose (c - 1)) ((m + 1).choose c) hc0 (by omega)
            (Nat.choose_pos (by omega)).ne' (by rw [mul_comm]; linarith [key])
          push_cast at this
          exact this
        · have hv' : ¬ VL (m + 1) c (true :: l) := by
            rintro ⟨h1, h2⟩; apply hv
            refine ⟨by simpa using h1, ?_⟩
            rw [List.count_cons_self] at h2; omega
          rw [if_neg hv, if_neg hv']; simp
      | false =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = false then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if ¬ x.val < c then seqSub m c l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_ge (m + 1) c hc, nsmul_eq_mul]
        by_cases hcm : c = m + 1
        · subst hcm
          have : ¬ VL (m + 1) (m + 1) (false :: l) := by
            rintro ⟨h1, h2⟩
            have := List.count_le_length (a := true) (l := l)
            simp at h1 h2; omega
          simp [this]
        rw [ih c (by omega)]
        by_cases hv : VL m c l
        · have hv' : VL (m + 1) c (false :: l) := by
            obtain ⟨h1, h2⟩ := hv; exact ⟨by simp [h1], by simpa using h2⟩
          rw [if_pos hv, if_pos hv']
          have key := Nat.choose_mul_succ_eq m c
          rw [← mul_assoc]
          have := ennreal_key (m + 1 - c) (m + 1) (m.choose c) ((m + 1).choose c) (by omega)
            (by omega) (Nat.choose_pos (by omega)).ne' (by rw [← key]; ring)
          push_cast at this ⊢
          exact this
        · have hv' : ¬ VL (m + 1) c (false :: l) := by
            rintro ⟨h1, h2⟩; exact hv ⟨by simpa using h1, by simpa using h2⟩
          rw [if_neg hv, if_neg hv']; simp
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
def spreadL {α : Type*} : List Bool → List α → List (Option α)
  | [], _ => []
  | true :: bs, x :: xs => some x :: spreadL bs xs
  | true :: bs, [] => none :: spreadL bs []
  | false :: bs, xs => none :: spreadL bs xs
variable {α : Type*}
theorem spreadL_length : ∀ (bs : List Bool) (xs : List α), (spreadL bs xs).length = bs.length
  | [], _ => rfl
  | true :: bs, _ :: xs => by simp [spreadL, spreadL_length bs xs]
  | true :: bs, [] => by simp [spreadL, spreadL_length bs []]
  | false :: bs, xs => by simp [spreadL, spreadL_length bs xs]
theorem spreadL_isSome : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).map Option.isSome = bs
  | [], _, _ => rfl
  | true :: bs, _ :: xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_some]
    rw [spreadL_isSome bs xs (by simp [List.count_cons] at h; omega)]
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_none]
    rw [spreadL_isSome bs xs (by simpa [List.count_cons] using h)]
theorem spreadL_filterMap : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).filterMap id = xs
  | [], xs, h => by simp at h; simp [spreadL, h]
  | true :: bs, x :: xs, h => by
    have := spreadL_filterMap bs xs (by simp [List.count_cons] at h; omega)
    simpa [spreadL] using this
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    have := spreadL_filterMap bs xs (by simpa [List.count_cons] using h)
    simpa [spreadL] using this
theorem spreadL_recon : ∀ (L : List (Option α)), spreadL (L.map Option.isSome) (L.filterMap id) = L
  | [] => rfl
  | none :: L => by have := spreadL_recon L; simpa [spreadL] using this
  | some x :: L => by have := spreadL_recon L; simpa [spreadL] using this
theorem spreadL_mem : ∀ (bs : List Bool) (xs : List α) (p : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → y ∈ xs
  | [], _, p, y, h => by simp [spreadL] at h
  | true :: bs, x :: xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h; simp [h]
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact List.mem_cons_of_mem _ (spreadL_mem bs xs p y h)
  | true :: bs, [], p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs [] p y h
  | false :: bs, xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs xs p y h
theorem spreadL_inj : ∀ (bs : List Bool) (xs : List α), xs.Nodup → ∀ (p q : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → (spreadL bs xs).getD q none = some y → p = q
  | [], _, _, p, q, y, h, _ => by simp [spreadL] at h
  | true :: bs, x :: xs, hn, p, q, y, hp, hq => by
    have hn' := List.nodup_cons.mp hn
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hp; exact absurd (spreadL_mem bs xs q x hq) hn'.1
    | succ p =>
      cases q with
      | zero =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hq; exact absurd (spreadL_mem bs xs p x hp) hn'.1
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn'.2 p q y hp hq]
  | true :: bs, [], hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs [] hn p q y hp hq]
  | false :: bs, xs, hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn p q y hp hq]
def toFunL {m : ℕ} (L : List (Option α)) : Fin m → Option α := fun q => L.getD q none
theorem toFunL_ofFn {m : ℕ} (A : Fin m → Option α) : toFunL (List.ofFn A) = A := by
  funext q; simp [toFunL]
theorem ofFn_toFunL {m : ℕ} (L : List (Option α)) (h : L.length = m) :
    List.ofFn (toFunL (m := m) L) = L := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [toFunL, List.getElem?_eq_getElem h2]
variable {n : ℕ}
def InjP {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) : Prop :=
  (∀ p q i, A p = some i → A q = some i → p = q) ∧ (∀ p i, A p = some i → i ∈ St) ∧
    (∀ i ∈ St, ∃ p, A p = some i)
noncomputable def e0 (St : Finset (Fin n)) (j : Fin St.card) : Fin n := St.orderEmbOfFin rfl j
theorem e0_mem (St : Finset (Fin n)) (j : Fin St.card) : e0 St j ∈ St :=
  St.orderEmbOfFin_mem rfl j
theorem e0_inj (St : Finset (Fin n)) : Function.Injective (e0 St) :=
  (St.orderEmbOfFin rfl).injective
theorem e0_surj (St : Finset (Fin n)) (i : Fin n) (hi : i ∈ St) : ∃ j, e0 St j = i := by
  refine ⟨(St.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  have := St.coe_orderIsoOfFin_apply rfl ((St.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  simp only [OrderIso.apply_symm_apply] at this
  simp only [e0]; rw [← this]
noncomputable def ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : List (Fin n) :=
  List.ofFn fun j => e0 St (γ j)
theorem ell_inj (St : Finset (Fin n)) : Function.Injective (ell St) := by
  intro γ γ' h
  have := List.ofFn_injective h
  ext j
  have := congrFun this j
  exact congrArg Fin.val (e0_inj St this)
theorem ell_nodup (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : (ell St γ).Nodup := by
  unfold ell
  rw [List.nodup_ofFn]
  exact (e0_inj St).comp γ.injective
theorem ell_length (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) :
    (ell St γ).length = St.card := by simp [ell]
theorem mem_ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (x : Fin n) :
    x ∈ ell St γ ↔ x ∈ St := by
  simp only [ell, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩; exact e0_mem St _
  · intro hx
    obtain ⟨j, hj⟩ := e0_surj St x hx
    exact ⟨γ.symm j, by simp [hj]⟩
theorem enum_exists (St : Finset (Fin n)) (l : List (Fin n)) (hnd : l.Nodup)
    (hlen : l.length = St.card) (hmem : ∀ x, x ∈ l ↔ x ∈ St) :
    ∃ γ : Equiv.Perm (Fin St.card), l = ell St γ := by
  classical
  let g : Fin St.card → Fin n := fun j => l.get ⟨j, by omega⟩
  have hg : ∀ j, g j ∈ St := fun j => (hmem _).mp (List.get_mem _ _)
  let k : Fin St.card → Fin St.card := fun j => Classical.choose (e0_surj St (g j) (hg j))
  have hk : ∀ j, e0 St (k j) = g j := fun j => Classical.choose_spec (e0_surj St (g j) (hg j))
  have kinj : Function.Injective k := by
    intro a b h
    have e : g a = g b := by rw [← hk a, ← hk b, h]
    have := (List.Nodup.get_inj_iff hnd).mp e
    exact Fin.ext (by simpa using congrArg Fin.val this)
  refine ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.mp kinj), ?_⟩
  apply List.ext_getElem (by simp [ell, hlen])
  intro i h1 h2
  simp only [ell, List.getElem_ofFn, Equiv.ofBijective_apply]
  rw [hk]; rfl
noncomputable def realL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (seqSub m St.card).bind fun bits =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map fun γ =>
      toFunL (spreadL bits (ell St γ))
noncomputable def canon (m : ℕ) (St : Finset (Fin n)) : Fin m → Option (Fin n) := fun q =>
  if h : q.val < St.card then some (e0 St ⟨q, h⟩) else none
noncomputable def idealL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun σ : Equiv.Perm (Fin m) => canon m St ∘ ⇑σ
theorem injP_spread {m : ℕ} (St : Finset (Fin n)) (bits : List Bool) (hb : VL m St.card bits)
    (γ : Equiv.Perm (Fin St.card)) : InjP St (toFunL (m := m) (spreadL bits (ell St γ))) := by
  have hc : (ell St γ).length = bits.count true := by rw [ell_length, hb.2]
  refine ⟨fun p q i hp hq => Fin.ext (spreadL_inj bits _ (ell_nodup St γ) p q i hp hq),
    fun p i hp => (mem_ell St γ i).mp (spreadL_mem bits _ p i hp), fun i hi => ?_⟩
  have hi' : i ∈ (spreadL bits (ell St γ)).filterMap id := by
    rw [spreadL_filterMap bits _ hc]; exact (mem_ell St γ i).mpr hi
  rw [List.mem_filterMap] at hi'
  obtain ⟨o, ho, hoi⟩ := hi'
  simp only [id] at hoi; subst hoi
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem ho
  have hpm : p < m := by rw [spreadL_length, hb.1] at hp; exact hp
  refine ⟨⟨p, hpm⟩, ?_⟩
  simp only [toFunL]
  rw [List.getD_eq_getElem _ _ hp, hpe]
theorem filterMap_ofFn_eq {m : ℕ} (A : Fin m → Option (Fin n)) :
    (List.ofFn A).filterMap id = (List.finRange m).filterMap A := by
  rw [List.ofFn_eq_map, List.filterMap_map]; rfl
theorem injP_list {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    ((List.ofFn A).filterMap id).Nodup ∧ ((List.ofFn A).filterMap id).length = St.card ∧
      ∀ x, x ∈ (List.ofFn A).filterMap id ↔ x ∈ St := by
  classical
  rw [filterMap_ofFn_eq]
  have hnd : ((List.finRange m).filterMap A).Nodup :=
    (List.nodup_finRange m).filterMap (fun a a' b ha ha' => hA.1 a a' b ha ha')
  have hmem : ∀ x, x ∈ (List.finRange m).filterMap A ↔ x ∈ St := by
    intro x
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨p, hp⟩ => hA.2.1 p x hp, fun hx => hA.2.2 x hx⟩
  refine ⟨hnd, ?_, hmem⟩
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp [hmem x]
theorem count_isSome {m : ℕ} (A : Fin m → Option (Fin n)) :
    ((List.ofFn A).map Option.isSome).count true = ((List.ofFn A).filterMap id).length := by
  induction (List.ofFn A) with
  | nil => rfl
  | cons o L ih =>
    cases o with
    | none => simp [ih]
    | some x => simp [List.count_cons, ih]
open Classical in
theorem realL_apply {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) (A : Fin m → Option (Fin n)) :
    realL m St A = if InjP St A then ((m.choose St.card : ENNReal))⁻¹ *
      ((St.card.factorial : ENNReal))⁻¹ else 0 := by
  classical
  unfold realL
  rw [PMF.bind_apply]
  split_ifs with hA
  · set L := List.ofFn A
    set bA := L.map Option.isSome
    obtain ⟨hnd, hlen, hmem⟩ := injP_list St A hA
    have hvA : VL m St.card bA := ⟨by simp [bA, L], by rw [count_isSome, hlen]⟩
    have hF : ∀ (bits : List Bool), VL m St.card bits → Function.Injective
        (fun γ : Equiv.Perm (Fin St.card) => toFunL (m := m) (spreadL bits (ell St γ))) := by
      intro bits hb γ γ' h
      have h1 := congrArg List.ofFn h
      simp only at h1
      rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1]),
        ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
      have h2 := congrArg (List.filterMap id) h1
      rw [spreadL_filterMap _ _ (by rw [ell_length, hb.2]),
        spreadL_filterMap _ _ (by rw [ell_length, hb.2])] at h2
      exact ell_inj St h2
    rw [tsum_eq_single bA]
    · rw [seqSub_apply m _ hm, if_pos hvA]
      congr 1
      obtain ⟨γ0, hγ0⟩ := enum_exists St _ hnd hlen hmem
      have e : toFunL (m := m) (spreadL bA (ell St γ0)) = A := by
        rw [← hγ0, spreadL_recon, toFunL_ofFn]
      rw [← e, uniform_map_inj_apply _ (hF bA hvA), Fintype.card_perm, Fintype.card_fin]
    · intro bits hne
      by_cases hb : VL m St.card bits
      · rw [map_apply_not_range _ _ _ ?_, mul_zero]
        intro γ he
        apply hne
        have h1 := congrArg List.ofFn he
        rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
        show bits = (List.ofFn A).map Option.isSome
        rw [← h1, spreadL_isSome _ _ (by rw [ell_length, hb.2])]
      · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]
  · refine ENNReal.tsum_eq_zero.mpr fun bits => ?_
    by_cases hb : VL m St.card bits
    · rw [map_apply_not_range _ _ _ ?_, mul_zero]
      intro γ he
      exact hA (he ▸ injP_spread St bits hb γ)
    · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]
theorem injP_canon {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) : InjP St (canon m St) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold canon at hp hq
    split_ifs at hp hq with h1 h2
    simp only [Option.some.injEq] at hp hq
    have := e0_inj St (hp.trans hq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · unfold canon at hp; split_ifs at hp with h1
    simp only [Option.some.injEq] at hp; rw [← hp]; exact e0_mem St _
  · obtain ⟨j, hj⟩ := e0_surj St i hi
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [canon, j.2, dif_pos]; rw [← hj]
theorem injP_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (σ : Equiv.Perm (Fin m)) : InjP St (A ∘ σ) := by
  refine ⟨fun p q i hp hq => σ.injective (hA.1 _ _ i hp hq), fun p i hp => hA.2.1 _ i hp,
    fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := hA.2.2 i hi
  exact ⟨σ.symm p, by simp [hp]⟩
theorem card_some {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    Fintype.card {q // A q ≠ none} = St.card := by
  classical
  have hs : ∀ q : {q // A q ≠ none}, ∃ i, A q = some i := fun q => Option.ne_none_iff_exists'.mp q.2
  let f : {q // A q ≠ none} → St := fun q => ⟨Classical.choose (hs q),
    hA.2.1 q _ (Classical.choose_spec (hs q))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : Classical.choose (hs a) = Classical.choose (hs b) := congrArg Subtype.val h
      apply Subtype.ext
      apply hA.1 a b (Classical.choose (hs a)) (Classical.choose_spec (hs a))
      rw [h']; exact Classical.choose_spec (hs b)
    · intro ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hA.2.2 i hi
      have hpn : A p ≠ none := by simp [hp]
      refine ⟨⟨p, hpn⟩, Subtype.ext ?_⟩
      have e : some i = some (Classical.choose (hs ⟨p, hpn⟩)) :=
        hp.symm.trans (Classical.choose_spec (hs ⟨p, hpn⟩))
      exact (Option.some.inj e).symm
  rw [Fintype.card_of_bijective hf]; simp
theorem trans_inj {m : ℕ} (St : Finset (Fin n)) (A A' : Fin m → Option (Fin n))
    (hA : InjP St A) (hA' : InjP St A') : ∃ τ : Equiv.Perm (Fin m), ∀ q, A (τ q) = A' q := by
  classical
  have hs : ∀ q : {q // A' q ≠ none}, ∃ i, A' q = some i := fun q =>
    Option.ne_none_iff_exists'.mp q.2
  have hp : ∀ q : {q // A' q ≠ none}, ∃ p, A p = A' q := by
    intro q
    obtain ⟨i, hi⟩ := hs q
    obtain ⟨p, hp⟩ := hA.2.2 i (hA'.2.1 q i hi)
    exact ⟨p, hp.trans hi.symm⟩
  let φ : {q // A' q ≠ none} → {p // A p ≠ none} := fun q =>
    ⟨Classical.choose (hp q), by rw [Classical.choose_spec (hp q)]; exact q.2⟩
  have hφ : ∀ q, A (φ q) = A' q := fun q => Classical.choose_spec (hp q)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b h
      have e : A' a = A' b := by rw [← hφ a, ← hφ b, h]
      obtain ⟨i, hi⟩ := hs a
      exact Subtype.ext (hA'.1 a b i hi (e ▸ hi))
    · intro ⟨p, hpn⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hpn
      obtain ⟨q, hq⟩ := hA'.2.2 i (hA.2.1 p i hi)
      refine ⟨⟨q, by simp [hq]⟩, Subtype.ext ?_⟩
      exact hA.1 _ _ i ((hφ ⟨q, _⟩).trans hq) hi
  have hc : Fintype.card {q // ¬ (A' q ≠ none)} = Fintype.card {p // ¬ (A p ≠ none)} := by
    have c1 := Fintype.card_subtype_compl (fun q => A' q ≠ none)
    have c2 := Fintype.card_subtype_compl (fun q => A q ≠ none)
    rw [card_some St A hA] at c2; rw [card_some St A' hA'] at c1
    rw [c1, c2]
  let e2 := Fintype.equivOfCardEq hc
  let τf : Fin m → Fin m := fun q =>
    if h : A' q ≠ none then (φ ⟨q, h⟩).1 else (e2 ⟨q, h⟩).1
  have hτ : ∀ q, A (τf q) = A' q := by
    intro q
    by_cases h : A' q ≠ none
    · simp only [τf, dif_pos h]; exact hφ ⟨q, h⟩
    · simp only [τf, dif_neg h]
      have := (e2 ⟨q, h⟩).2
      push Not at h this
      rw [h, this]
  have inj : Function.Injective τf := by
    intro a b hab
    by_cases ha : A' a ≠ none
    · by_cases hb : A' b ≠ none
      · simp only [τf, dif_pos ha, dif_pos hb] at hab
        exact congrArg Subtype.val (bij.1 (Subtype.ext hab))
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at hb; rw [e1, hb] at e2; exact ha e2
    · by_cases hb : A' b ≠ none
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at ha; rw [e1, ha] at e2; exact hb e2.symm
      · simp only [τf, dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val ((e2.injective) (Subtype.ext hab))
  exact ⟨Equiv.ofBijective τf (Finite.injective_iff_bijective.mp inj), hτ⟩
theorem idealL_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n))
    (τ : Equiv.Perm (Fin m)) : idealL m St (A ∘ τ) = idealL m St A := by
  have e : idealL m St = (idealL m St).map (fun B => B ∘ τ) := by
    unfold idealL
    rw [PMF.map_comp]
    have := OblivRAMLib.uniform_map_equiv (Equiv.mulRight τ)
    conv_lhs => rw [← this]
    rw [PMF.map_comp]
    rfl
  rw [e, map_apply_inj _ (fun B : Fin m → Option (Fin n) => B ∘ τ) ?_ A]
  · rw [← e]
  · intro B B' h
    funext q
    have := congrFun h (τ.symm q)
    simpa using this
theorem realL_eq_idealL {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) :
    realL m St = idealL m St := by
  classical
  apply pmf_eq_of_const (InjP St)
  · intro a b ha hb; rw [realL_apply St hm, realL_apply St hm, if_pos ha, if_pos hb]
  · intro a ha; rw [realL_apply St hm, if_neg ha]
  · intro a b ha hb
    obtain ⟨τ, hτ⟩ := trans_inj St a b ha hb
    have : b = a ∘ τ := funext fun q => (hτ q).symm
    rw [this, idealL_comp]
  · intro a ha
    unfold idealL
    exact map_apply_not_range _ _ _ (fun σ he => ha (by rw [← he]; exact injP_comp St _ (injP_canon St hm) σ))
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {n : ℕ}
def lidx (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter fun p => decide (π p ∈ St)).map π
noncomputable def relab (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : Equiv.Perm (Fin n) :=
  γ.extendDomain (St.orderIsoOfFin rfl).toEquiv
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w n K : ℕ}
def dropS (St : Finset (Fin n)) (I : Fin n → Elem w) : Fin n → Elem w :=
  fun i => if i ∈ St then none else I i
noncomputable def stashLaw (m₁ : ℕ) (I : Fin n → Elem w) (St : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) : PMF (Fin m₁ → Elem w) :=
  (seqSub m₁ St.card).map fun bits => placeArr I (toFunL (spreadL bits (lidx π St)))
structure SpecX (M : Machine w K) (fuel j m₁ : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  stash : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → Good O I →
    (St O I).card ≤ m₁ ∧ ∀ i ∈ St O I, I i ≠ none
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ μ : PMF (Regs w K × Mem w),
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
        μ.map (fun x => some (x.1, x.2, tb)) ∧
      (∀ x ∈ μ.support, Rep O (dropS (St O I) I ∘ π) x.1 x.2) ∧
      μ.map (fun x => readArrAt (3 * n) m₁ x.2) = stashLaw m₁ I (St O I) π
  lookup : ∀ (O : Oracle w) X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
end OblivRAMLib2.SecX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAMLib2.SecXComb
variable {n : ℕ}
abbrev GU (U : Finset (Fin n)) := {γ : Equiv.Perm (Fin n) // ∀ i, i ∉ U → γ i = i}
instance instFlatX6 (U : Finset (Fin n)) : Nonempty (GU U) := ⟨⟨1, fun _ _ => rfl⟩⟩
def relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) : Fin m → Option (Fin n) :=
  Option.map γ.symm ∘ A
def domL {m : ℕ} (A : Fin m → Option (Fin n)) : List Bool := List.ofFn fun p => (A p).isSome
theorem gu_mem {U : Finset (Fin n)} (γ : GU U) {i : Fin n} (hi : i ∈ U) : γ.1 i ∈ U := by
  by_contra h
  have e := γ.1.injective (γ.2 (γ.1 i) h)
  rw [e] at h; exact h hi
theorem gu_symm_mem {U : Finset (Fin n)} (γ : GU U) {i : Fin n} (hi : i ∈ U) : γ.1.symm i ∈ U := by
  by_contra h
  have := γ.2 _ h
  rw [Equiv.apply_symm_apply] at this
  exact h (this ▸ hi)
theorem injP_relab {m : ℕ} {U : Finset (Fin n)} (γ : GU U) (A : Fin m → Option (Fin n))
    (hA : InjP U A) : InjP U (relab γ.1 A) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · simp only [relab, Function.comp, Option.map_eq_some_iff] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, hab⟩ := hq
    have : b = a := γ.1.symm.injective hab
    subst this
    exact hA.1 p q b ha hb
  · simp only [relab, Function.comp, Option.map_eq_some_iff] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact gu_symm_mem γ (hA.2.1 p a ha)
  · obtain ⟨p, hp⟩ := hA.2.2 (γ.1 i) (gu_mem γ hi)
    exact ⟨p, by simp [relab, hp]⟩
theorem domL_relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) :
    domL (relab γ A) = domL A := by
  unfold domL relab; congr 1; funext p; simp
theorem relab_inj {m : ℕ} {U : Finset (Fin n)} (A : Fin m → Option (Fin n)) (hA : InjP U A)
    (γ δ : GU U) (h : relab γ.1 A = relab δ.1 A) : γ = δ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ U
  · obtain ⟨p, hp⟩ := hA.2.2 (γ.1 i) (gu_mem γ hi)
    have e := congrFun h p
    simp only [relab, Function.comp, hp, Option.map_some, Equiv.symm_apply_apply,
      Option.some.injEq] at e
    have := congrArg δ.1 e
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · rw [γ.2 i hi, δ.2 i hi]
theorem relab_exists {m : ℕ} {U : Finset (Fin n)} (A B : Fin m → Option (Fin n))
    (hA : InjP U A) (hB : InjP U B) (hd : ∀ p, (A p).isSome = (B p).isSome) :
    ∃ γ : GU U, relab γ.1 A = B := by
  classical
  have hpos : ∀ i : Fin n, i ∈ U → ∃ q : Fin m × Fin n, A q.1 = some i ∧ B q.1 = some q.2 := by
    intro i hi
    obtain ⟨p, hp⟩ := hA.2.2 i hi
    have hs := hd p
    rw [hp, Option.isSome_some] at hs
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs.symm
    exact ⟨(p, j), hp, hj⟩
  let g : Fin n → Fin n := fun i => if h : i ∈ U then (Classical.choose (hpos i h)).2 else i
  have hg : ∀ i (h : i ∈ U), A (Classical.choose (hpos i h)).1 = some i ∧
      B (Classical.choose (hpos i h)).1 = some (g i) := by
    intro i h
    have := Classical.choose_spec (hpos i h)
    simp only [g, dif_pos h]; exact this
  have gU : ∀ i, i ∈ U → g i ∈ U := fun i h => hB.2.1 _ _ (hg i h).2
  have ginj : Function.Injective g := by
    intro i i' e
    by_cases hi : i ∈ U <;> by_cases hi' : i' ∈ U
    · have h1 := hg i hi
      have h2 := hg i' hi'
      have hp := hB.1 _ _ _ h1.2 (e ▸ h2.2)
      have := h1.1
      rw [hp, h2.1] at this
      exact (Option.some.inj this).symm
    · exfalso; have := gU i hi; rw [e] at this; simp only [g, dif_neg hi'] at this; exact hi' this
    · exfalso; have := gU i' hi'; rw [← e] at this; simp only [g, dif_neg hi] at this; exact hi this
    · simpa [g, dif_neg hi, dif_neg hi'] using e
  let eq := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  refine ⟨⟨eq.symm, fun i hi => ?_⟩, ?_⟩
  · apply eq.injective
    rw [Equiv.apply_symm_apply]
    show i = g i
    simp only [g, dif_neg hi]
  · funext p
    simp only [relab, Function.comp, Equiv.symm_symm]
    cases hAp : A p with
    | none =>
      have := hd p
      rw [hAp] at this
      simp only [Option.isSome_none] at this
      cases hBp : B p with
      | none => rfl
      | some j => rw [hBp] at this; simp at this
    | some i =>
      have hi : i ∈ U := hA.2.1 p i hAp
      have h1 := hg i hi
      have hpp := hA.1 _ _ _ h1.1 hAp
      rw [hpp] at h1
      simp only [Option.map_some]
      rw [h1.2]; rfl
theorem domL_eq_iff {m : ℕ} (A B : Fin m → Option (Fin n)) :
    domL A = domL B ↔ ∀ p, (A p).isSome = (B p).isSome := by
  unfold domL
  rw [List.ofFn_inj]
  exact ⟨fun h p => congrFun h p, fun h => funext h⟩
end SmallX
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb
variable {w : ℕ}
theorem domL_VL' {N k : ℕ} {U : Finset (Fin N)} (A : Fin k → Option (Fin N)) (hA : InjP U A) :
    VL k U.card (SmallX.domL A) := by
  refine ⟨by simp [SmallX.domL], ?_⟩
  have h1 : SmallX.domL A = (List.ofFn A).map Option.isSome := by
    unfold SmallX.domL; rw [List.map_ofFn]; rfl
  rw [h1, count_isSome, (injP_list U A hA).2.1]
theorem relab_law' {N : ℕ} (k : ℕ) (U : Finset (Fin N)) (hU : U.card ≤ k)
    (ι : List Bool → Fin k → Option (Fin N))
    (hι : ∀ bits, VL k U.card bits → InjP U (ι bits) ∧ SmallX.domL (ι bits) = bits) :
    (seqSub k U.card).bind (fun bits =>
      (PMF.uniformOfFintype (SmallX.GU U)).map (fun γ => SmallX.relab γ.1 (ι bits))) =
      idealL k U := by
  classical
  rw [← realL_eq_idealL U hU]
  set c0 : ENNReal := ((k.choose U.card : ENNReal))⁻¹ * ((Fintype.card (SmallX.GU U) : ENNReal))⁻¹
  have hval : ∀ A, InjP U A → ((seqSub k U.card).bind (fun bits =>
      (PMF.uniformOfFintype (SmallX.GU U)).map (fun γ => SmallX.relab γ.1 (ι bits)))) A = c0 := by
    intro A hA
    have hd := domL_VL' A hA
    rw [PMF.bind_apply, tsum_eq_single (SmallX.domL A)]
    · rw [seqSub_apply k U.card hU, if_pos hd]
      obtain ⟨hI, hD⟩ := hι _ hd
      obtain ⟨γ0, hγ0⟩ := SmallX.relab_exists (ι (SmallX.domL A)) A hI hA (fun p => by
        have := (SmallX.domL_eq_iff (ι (SmallX.domL A)) A).mp hD p; exact this)
      have := uniform_map_inj_apply (fun γ : SmallX.GU U => SmallX.relab γ.1 (ι (SmallX.domL A)))
        (fun γ δ h => SmallX.relab_inj _ hI γ δ h) γ0
      simp only [hγ0] at this
      rw [this]
    · intro bits hb
      by_cases hv : VL k U.card bits
      · rw [map_apply_not_range _ _ _ (fun γ he => hb ?_), mul_zero]
        rw [← he, SmallX.domL_relab, (hι bits hv).2]
      · rw [seqSub_apply k U.card hU, if_neg hv, zero_mul]
  apply pmf_eq_of_const (InjP U)
  · intro A B hA hB; rw [hval A hA, hval B hB]
  · intro A hA
    rw [PMF.bind_apply]
    refine ENNReal.tsum_eq_zero.mpr fun bits => ?_
    by_cases hv : VL k U.card bits
    · rw [map_apply_not_range _ _ _ (fun γ he => hA ?_), mul_zero]
      rw [← he]; exact SmallX.injP_relab γ _ (hι bits hv).1
    · rw [seqSub_apply k U.card hU, if_neg hv, zero_mul]
  · intro A B hA hB; rw [realL_apply U hU, realL_apply U hU, if_pos hA, if_pos hB]
  · intro A hA; rw [realL_apply U hU, if_neg hA]
theorem perm_of_counts {k : ℕ} (C D : Fin k → Elem w)
    (h : ∀ e, (Finset.univ.filter fun j => C j = some e).card =
      (Finset.univ.filter fun j => D j = some e).card) :
    ∃ σ : Equiv.Perm (Fin k), C = D ∘ ⇑σ := by
  classical
  have hsum : ∀ E : Fin k → Elem w, k = ∑ v : Elem w, (Finset.univ.filter fun j => E j = v).card :=
    fun E => by
      have := Finset.card_eq_sum_card_fiberwise (f := E) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using this
  have hall : ∀ v : Elem w, (Finset.univ.filter fun j => C j = v).card =
      (Finset.univ.filter fun j => D j = v).card := by
    intro v
    rcases v with _ | e
    · have h1 := hsum C
      have h2 := hsum D
      rw [Fintype.sum_option] at h1 h2
      have h3 : ∑ e : Word w × Word w, (Finset.univ.filter fun j => C j = some e).card =
          ∑ e : Word w × Word w, (Finset.univ.filter fun j => D j = some e).card :=
        Finset.sum_congr rfl fun e _ => h e
      omega
    · exact h e
  let e : ∀ v : Elem w, {j // C j = v} ≃ {j // D j = v} := fun v =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hall v)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext j
  exact (Equiv.ofFiberEquiv_map e j).symm
theorem card_getD (l : List Bool) :
    (Finset.univ.filter fun j : Fin l.length => l.getD j false = true).card = l.count true := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih,
      List.count_cons]
    cases b <;> simp <;> omega
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb
variable {w n m : ℕ}
def extB (n m : ℕ) (bits : List Bool) : Fin (n + m) → Bool :=
  fun j => if (j : ℕ) < n then bits.getD j false else false
def marksZ {N : ℕ} (Z : Fin N → Elem w) : Fin N → Bool := fun i => (Z i).isSome
def realSet {N : ℕ} (Z : Fin N → Elem w) : Finset (Fin N) :=
  Finset.univ.filter fun i => (Z i).isSome = true
def cntR {N : ℕ} (Z : Fin N → Elem w) : ℕ := (realSet Z).card
def DistOK {N : ℕ} (σD : (Fin N → Bool) → (Fin N → Bool) → Equiv.Perm (Fin N)) : Prop :=
  ∀ μ A : Fin N → Bool, (Finset.univ.filter fun i => μ i = true).card =
    (Finset.univ.filter fun i => A i = true).card → ∀ j, μ (σD μ A j) = A j
def spreadOut (n m : ℕ) (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (Z : Fin (n + m) → Elem w) (bits : List Bool) : Fin n → Elem w :=
  fun j => Z (σD (marksZ Z) (extB n m bits) (Fin.castAdd m j))
def IntOK (interK : (Fin n → Elem w) → (Fin m → Elem w) → PMF (Fin (n + m) → Elem w)) : Prop :=
  ∀ (A : Fin n → Elem w) (B : Fin m → Elem w),
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ₁ : Equiv.Perm (Fin m) =>
        interK (A ∘ ⇑σ) (B ∘ ⇑σ₁)) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin (n + m)))).map fun ρ : Equiv.Perm (Fin (n + m)) =>
      Fin.append A B ∘ ⇑ρ
noncomputable def MgOf (interK : (Fin n → Elem w) → (Fin m → Elem w) → PMF (Fin (n + m) → Elem w))
    (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m))) (tM : Trace) :
    (Fin n → Elem w) → (Fin m → Elem w) → PMF ((Fin n → Elem w) × Trace) := fun X Y =>
  (interK X Y).bind fun Z => (seqSub n (cntR Z)).map fun bits => (spreadOut n m σD Z bits, tM)
theorem card_extB (bits : List Bool) (hl : bits.length = n) :
    (Finset.univ.filter fun j : Fin (n + m) => extB n m bits j = true).card = bits.count true := by
  classical
  subst hl
  rw [← card_getD]
  symm
  refine Finset.card_bij (fun j _ => Fin.castAdd m j) ?_ (fun i _ j _ h => Fin.castAdd_injective _ _ h) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp only [extB, Fin.val_castAdd, j.2, if_true]
    exact hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    unfold extB at hj
    split_ifs at hj with h
    exact ⟨⟨j, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩
theorem cntR_comp {N : ℕ} (Z : Fin N → Elem w) (ρ : Equiv.Perm (Fin N)) : cntR (Z ∘ ⇑ρ) = cntR Z := by
  classical
  unfold cntR realSet
  refine Finset.card_bij (fun i _ => ρ i) (fun i hi => by simpa using hi)
    (fun i _ j _ h => ρ.injective h) (fun i hi => ⟨ρ.symm i, by simpa using hi, by simp⟩)
theorem seqSub_supp {k c : ℕ} (hc : c ≤ k) (bits : List Bool) (hb : bits ∈ (seqSub k c).support) :
    VL k c bits := by
  by_contra h
  rw [PMF.mem_support_iff, seqSub_apply k c hc, if_neg h] at hb
  exact hb rfl
def iota (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (bits : List Bool) :
    Fin n → Option (Fin (n + m)) := fun j =>
  if extB n m bits (Fin.castAdd m j) then
    some (ρ (σD (marksZ (W ∘ ⇑ρ)) (extB n m bits) (Fin.castAdd m j))) else none
theorem dist_count (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (bits : List Bool)
    (hb : VL n (cntR W) bits) :
    (Finset.univ.filter fun i => marksZ (W ∘ ⇑ρ) i = true).card =
      (Finset.univ.filter fun i => extB n m bits i = true).card := by
  rw [card_extB bits hb.1, hb.2, ← cntR_comp W ρ]
  rfl
theorem spread_eq (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (hD : DistOK σD) (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (bits : List Bool)
    (hb : VL n (cntR W) bits) : spreadOut n m σD (W ∘ ⇑ρ) bits = placeArr W (iota σD W ρ bits) := by
  funext j
  have hd := hD _ _ (dist_count W ρ bits hb) (Fin.castAdd m j)
  dsimp only [spreadOut, iota, placeArr]
  by_cases hx : extB n m bits (Fin.castAdd m j) = true
  · rw [if_pos hx]; rfl
  · rw [if_neg hx]
    have : marksZ (W ∘ ⇑ρ) (σD (marksZ (W ∘ ⇑ρ)) (extB n m bits) (Fin.castAdd m j)) = false := by
      rw [hd]; simpa using hx
    have h3 : ((W ∘ ⇑ρ) (σD (marksZ (W ∘ ⇑ρ)) (extB n m bits) (Fin.castAdd m j))).isSome = false :=
      this
    rcases hh : (W ∘ ⇑ρ) (σD (marksZ (W ∘ ⇑ρ)) (extB n m bits) (Fin.castAdd m j)) with _ | x
    · rfl
    · rw [hh] at h3; simp at h3
theorem iota_injP (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (hD : DistOK σD) (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (bits : List Bool)
    (hb : VL n (cntR W) bits) : InjP (realSet W) (iota σD W ρ bits) := by
  have hd := hD _ _ (dist_count W ρ bits hb)
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold iota at hp hq
    split_ifs at hp hq
    have := (Option.some.inj hp).trans (Option.some.inj hq).symm
    exact Fin.castAdd_injective _ _ ((σD _ _).injective (ρ.injective this))
  · unfold iota at hp
    split_ifs at hp with hx
    rw [← Option.some.inj hp]
    have := hd (Fin.castAdd m p)
    rw [hx] at this
    simpa [realSet, marksZ] using this
  · set x := (σD (marksZ (W ∘ ⇑ρ)) (extB n m bits)).symm (ρ.symm i)
    have hx : extB n m bits x = true := by
      rw [← hd x]
      simp only [x, Equiv.apply_symm_apply, marksZ, Function.comp_apply]
      simpa [realSet] using hi
    have hxn : (x : ℕ) < n := by
      by_contra h; simp [extB, h] at hx
    refine ⟨⟨x, hxn⟩, ?_⟩
    have hc : Fin.castAdd m (⟨x, hxn⟩ : Fin n) = x := Fin.ext rfl
    unfold iota
    rw [hc, if_pos hx]
    simp [x]
theorem iota_domL (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (bits : List Bool)
    (hl : bits.length = n) : SmallX.domL (iota σD W ρ bits) = bits := by
  unfold SmallX.domL
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn, iota]
    have hi : i < n := by simpa using h1
    split_ifs with hx
    · simp only [extB, Fin.val_castAdd, hi, if_true] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at hx
      simpa using hx.symm
    · simp only [extB, Fin.val_castAdd, hi, if_true, Bool.not_eq_true] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at hx
      simpa using hx.symm
theorem iota_relab (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (W : Fin (n + m) → Elem w) (ρ : Equiv.Perm (Fin (n + m))) (τ : SmallX.GU (realSet W))
    (bits : List Bool) :
    iota σD W (ρ.trans τ.1.symm) bits = SmallX.relab τ.1 (iota σD W ρ bits) := by
  have hm : marksZ (W ∘ ⇑(ρ.trans τ.1.symm)) = marksZ (W ∘ ⇑ρ) := by
    funext i
    simp only [marksZ, Function.comp_apply, Equiv.trans_apply]
    by_cases hi : ρ i ∈ realSet W
    · have h2 := SmallX.gu_symm_mem τ hi
      simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
      rw [hi, h2]
    · have : τ.1 (ρ i) = ρ i := τ.2 _ hi
      have h3 : τ.1.symm (ρ i) = ρ i := by
        conv_lhs => rw [← this]
        simp
      rw [h3]
  funext j
  unfold iota SmallX.relab
  rw [hm]
  simp only [Function.comp_apply]
  split_ifs <;> simp
theorem uniform_trans {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun ρ => ρ.trans τ) =
      PMF.uniformOfFintype (Equiv.Perm (Fin N)) :=
  OblivRAMLib.uniform_map_equiv (Equiv.mulLeft τ)
theorem pmf_map_congr_supp {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha]; simp
theorem spread_law (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (hD : DistOK σD) (W : Fin (n + m) → Elem w) (hc : cntR W ≤ n) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin (n + m)))).bind (fun ρ =>
      (seqSub n (cntR W)).map fun bits => spreadOut n m σD (W ∘ ⇑ρ) bits) =
      (idealL n (realSet W)).map (placeArr W) := by
  classical
  have h1 : ∀ ρ : Equiv.Perm (Fin (n + m)), (seqSub n (cntR W)).map
      (fun bits => spreadOut n m σD (W ∘ ⇑ρ) bits) =
      (seqSub n (cntR W)).map (fun bits => placeArr W (iota σD W ρ bits)) := fun ρ =>
    pmf_map_congr_supp _ _ _ fun bits hb => spread_eq σD hD W ρ bits (seqSub_supp hc bits hb)
  simp only [h1]
  have hU : (PMF.uniformOfFintype (Equiv.Perm (Fin (n + m)))) =
      (PMF.uniformOfFintype (SmallX.GU (realSet W))).bind fun τ =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (n + m)))).map fun ρ => ρ.trans τ.1.symm := by
    simp only [uniform_trans, PMF.bind_const]
  rw [hU, PMF.bind_bind]
  simp only [bind_map', iota_relab]
  rw [PMF.bind_comm]
  refine bind_eq_of_supp _ _ _ fun ρ _ => ?_
  have h2 : ((PMF.uniformOfFintype (SmallX.GU (realSet W))).bind fun τ =>
      (seqSub n (cntR W)).map fun bits => placeArr W (SmallX.relab τ.1 (iota σD W ρ bits))) =
      ((seqSub n (realSet W).card).bind fun bits =>
        (PMF.uniformOfFintype (SmallX.GU (realSet W))).map fun τ =>
          SmallX.relab τ.1 (iota σD W ρ bits)).map (placeArr W) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    unfold PMF.map
    rw [PMF.bind_comm]
    rfl
  rw [h2, relab_law' n (realSet W) hc (iota σD W ρ) fun bits hb =>
    ⟨iota_injP σD hD W ρ bits hb, iota_domL σD W ρ bits hb.1⟩]
end WrapC
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb
variable {w n m : ℕ}
theorem placeArr_count {N k : ℕ} (W : Fin N → Elem w) (P : Fin k → Option (Fin N))
    (hP : InjP (realSet W) P) (e : Word w × Word w) :
    (Finset.univ.filter fun j => placeArr W P j = some e).card =
      (Finset.univ.filter fun i => W i = some e).card := by
  classical
  have hB : ∀ j, placeArr W P j = some e → ∃ i, P j = some i ∧ W i = some e := by
    intro j hj
    unfold placeArr at hj
    revert hj
    rcases P j with _ | i
    · intro hj; simp at hj
    · intro hj; exact ⟨i, rfl, hj⟩
  refine Finset.card_bij (fun j hj => Classical.choose (hB j (Finset.mem_filter.1 hj).2)) ?_ ?_ ?_
  · intro j hj
    have hc := Classical.choose_spec (hB j (Finset.mem_filter.1 hj).2)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.2⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Classical.choose_spec (hB j₁ (Finset.mem_filter.1 hj₁).2)).1
    have h2 := (Classical.choose_spec (hB j₂ (Finset.mem_filter.1 hj₂).2)).1
    rw [heq] at h1
    exact hP.1 _ _ _ h1 h2
  · intro i hi
    have hWi := (Finset.mem_filter.1 hi).2
    have hR : i ∈ realSet W := by simp [realSet, hWi]
    obtain ⟨j, hj⟩ := hP.2.2 i hR
    have hjm : j ∈ Finset.univ.filter fun j => placeArr W P j = some e := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold placeArr; rw [hj]; exact hWi
    refine ⟨j, hjm, ?_⟩
    have hc := (Classical.choose_spec (hB j (Finset.mem_filter.1 hjm).2)).1
    exact Option.some.inj (hc.symm.trans hj)
theorem append_count (A : Fin n → Elem w) (B : Fin m → Elem w) (e : Word w × Word w) :
    (Finset.univ.filter fun i => Fin.append A B i = some e).card =
      (Finset.univ.filter fun i => A i = some e).card +
        (Finset.univ.filter fun j => B j = some e).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
theorem card_isSome_eq_sum {k : ℕ} (E : Fin k → Elem w) :
    (Finset.univ.filter fun j => (E j).isSome = true).card =
      ∑ e : Word w × Word w, (Finset.univ.filter fun j => E j = some e).card := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := E) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h1' : k = ∑ v : Elem w, (Finset.univ.filter fun j => E j = v).card := h1
  rw [Fintype.sum_option] at h1'
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => (E j).isSome = true)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter fun j => ¬ (E j).isSome = true) =
      Finset.univ.filter fun j => E j = none := by
    ext j; simp
  rw [h3] at h2
  omega
theorem mergeOK_of (interK : (Fin n → Elem w) → (Fin m → Elem w) → PMF (Fin (n + m) → Elem w))
    (σD : (Fin (n + m) → Bool) → (Fin (n + m) → Bool) → Equiv.Perm (Fin (n + m)))
    (hI : IntOK interK) (hD : DistOK σD) (tM : Trace) :
    MergeOK (MgOf interK σD tM) (PMF.pure tM) := by
  classical
  intro A C B hSR
  set W := Fin.append A B with hWdef
  have hcnt : ∀ e, (Finset.univ.filter fun j => C j = some e).card =
      (Finset.univ.filter fun i => W i = some e).card := fun e => by
    rw [hSR e, append_count]
  have hc : cntR W ≤ n := by
    unfold cntR realSet
    rw [card_isSome_eq_sum W, ← Finset.sum_congr rfl fun e _ => hcnt e, ← card_isSome_eq_sum C]
    simpa using Finset.card_le_univ (Finset.univ.filter fun j => (C j).isSome = true)
  unfold MgOf
  have e1 : ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ₁ : Equiv.Perm (Fin m) =>
        (interK (A ∘ ⇑σ) (B ∘ ⇑σ₁)).bind fun Z =>
          (seqSub n (cntR Z)).map fun bits => (spreadOut n m σD Z bits, tM)) =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ₁ : Equiv.Perm (Fin m) =>
        interK (A ∘ ⇑σ) (B ∘ ⇑σ₁)).bind fun Z =>
          (seqSub n (cntR Z)).map fun bits => (spreadOut n m σD Z bits, tM) := by
    simp only [PMF.bind_bind]
  rw [e1, hI A B, bind_map']
  have e3 : (fun a : Equiv.Perm (Fin (n + m)) => PMF.map (fun bits =>
      (spreadOut n m σD (Fin.append A B ∘ ⇑a) bits, tM)) (seqSub n (cntR (Fin.append A B ∘ ⇑a)))) =
      fun a : Equiv.Perm (Fin (n + m)) => ((seqSub n (cntR W)).map fun bits => spreadOut n m σD (W ∘ ⇑a) bits).map
        fun X => (X, tM) := by
    funext a; rw [cntR_comp, PMF.map_comp]; rfl
  rw [e3, ← PMF.map_bind]
  rw [spread_law σD hD W hc, PMF.pure_bind]
  obtain ⟨ρ0, hρ0⟩ := perm_of_counts C (placeArr W (canon n (realSet W))) fun e => by
    rw [hcnt e, placeArr_count W _ (injP_canon (realSet W) hc) e]
  unfold idealL
  rw [PMF.map_comp, PMF.map_comp, hρ0]
  conv_rhs => rw [← OblivRAMLib.uniform_map_equiv (Equiv.mulLeft ρ0⁻¹), PMF.map_comp]
  congr 1
  funext σ
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  funext x
  simp only [Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Equiv.Perm.coe_inv,
    Equiv.apply_symm_apply]
  rfl
end WrapC
end
section
set_option autoImplicit false
namespace SmallX.EmbedR960
open OblivRAM OblivRAMLib PerfORAM
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 960
def iR : Fin (960 + 3) := 959
def iGh : Fin (960 + 3) := 960
def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (960 + 3) := ⟨(3 + j) % 963, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (960 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instFlatX7 : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def KeptR (i : Fin (960 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
instance instFlatX8 (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 960 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)
section run
variable (c : Circ w) (M : Machine w 960) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
end run
end SmallX.EmbedR960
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
theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten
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
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)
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
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]
theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]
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
set_option autoImplicit false
namespace SmallX.Pack
open OblivCircuit OptCompactLib
variable {w : ℕ}
structure PG (N : ℕ) where
  us : List ℕ
  nd : us.Nodup
  cs : List (Comparator N)
variable {N : ℕ}
end SmallX.Pack
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack OblivRAMLib2.SecXComb
variable {w : ℕ}
local instance instFlatX9 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
def low (b x : ℕ) : ℕ := x % 2 ^ (b - 1)
def tg (b y : ℕ) (a : Bool) : ℕ := low b y + (if a then 0 else 2 ^ (b - 1))
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack OblivRAMLib2.SecXComb
variable {w : ℕ}
local instance instFlatX10 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack
variable {w : ℕ}
local instance instFlatX11 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.Scan
open OblivCircuit OptCompactLib
variable {w : ℕ}
local instance instFlatX12 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
end SmallX.Scan
end
section
set_option autoImplicit false
namespace SmallX.PScan
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.Scan
variable {w : ℕ}
local instance instFlatX13 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
end SmallX.PScan
end
section
namespace OblivRAMLib.CkPeel
variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)
def deg (st : Fin n → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v).card
def step (st : Fin n → ℕ) : Fin n → ℕ := fun i =>
  if st i = 1 then (if deg b st (b i 0) ≤ 3 then 2 else if deg b st (b i 1) ≤ 3 then 3 else 1)
  else st i
def held (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Prop :=
  (st i = 2 ∧ b i 0 = v) ∨ (st i = 3 ∧ b i 1 = v)
instance instFlatX14 (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Decidable (held b st i v) := by
  unfold held; infer_instance
def iter (L : ℕ) (st : Fin n → ℕ) : Fin n → ℕ := (step b)^[L] st
end OblivRAMLib.CkPeel
end
section
set_option autoImplicit false
namespace SmallX.PPeel
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PScan
open OblivRAMLib.CkPeel Finset
variable {w : ℕ}
variable {K : ℕ}
def qOf (x : Fin (2 ^ (K + 1))) : Fin (2 ^ K) :=
  ⟨x.val / 2, by
    have h1 := x.2
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega⟩
def tOf (x : Fin (2 ^ (K + 1))) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩
end SmallX.PPeel
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecX
  OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w n K : ℕ}
abbrev Bins (j : ℕ) := Fin (2 ^ j) × Fin (2 ^ j)
def hvec {j : ℕ} (F : Word w → Bins j) (I : Fin n → Elem w) : Fin n → Option (Bins j) :=
  fun i => (I i).map fun kv => F kv.1
noncomputable def placedSet {m : ℕ} (s : Fin m → Option (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => Placed s i)
def marks {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w) : Fin L → Bool :=
  fun t => ((ℓ t).bind X).isSome
def cntM {L : ℕ} (mk : Fin L → Bool) : ℕ := (Finset.univ.filter fun t => mk t = true).card
def outArr {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (θ : Fin n → Option (Fin L)) : Fin n → Elem w :=
  fun p => ((θ p).bind ℓ).bind X
def ThetaOK {L : ℕ} (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)) : Prop :=
  ∀ mk bits, VL n (cntM mk) bits →
    (∀ p q t, θ mk bits p = some t → θ mk bits q = some t → p = q) ∧
    (∀ p : Fin n, (θ mk bits p).isSome = bits.getD p false) ∧
    (∀ p t, θ mk bits p = some t → mk t = true) ∧
    (∀ t, mk t = true → ∃ p, θ mk bits p = some t)
def LayOK {L m₁ : ℕ} {β : Type*} (hv : Fin n → Option β) (ℓ : Fin L → Option (Fin n))
    (s : Fin m₁ → Option (Fin n)) : Prop :=
  (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') ∧
  (∀ p q i, s p = some i → s q = some i → p = q) ∧
  (∀ t p i, ℓ t = some i → s p = some i → False) ∧
  (∀ i, (hv i).isSome ↔ ((∃ t, ℓ t = some i) ∨ (∃ p, s p = some i)))
structure SpecB (M : Machine w K) (fuel j m₁ L : ℕ) (H : Oracle w → Word w → Bins j)
    (Λ₁ : Type) [Fintype Λ₁] [Nonempty Λ₁] (act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁)
    (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (ν : PMF Trace) (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L))
    (Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (te : Trace) (LT : Bins j → Trace) : Prop where
  valid : ∀ hv l, LayOK hv (lay hv l) (stp hv l)
  equiv : ∀ (γ : Equiv.Perm (Fin n)) hv l,
    lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧ stp (hv ∘ γ) (act γ l) = relab γ (stp hv l)
  theta : ThetaOK θ
  build : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I →
    Good O I → ∃ μ : PMF ((Λ₁ × Equiv.Perm (Fin m₁)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ₁ × Equiv.Perm (Fin m₁))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (hvec (H O) I) x.1.1) (dropS (placedSet (stp (hvec (H O) I) x.1.1)) I)
          x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m₁ x.2.2.2 = placeArr I (stp (hvec (H O) I) x.1.1 ∘ ⇑x.1.2)
  lookup : ∀ (O : Oracle w) ℓ X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O ℓ X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O ℓ (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m →
    ∃ f : Bins j → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O ℓ X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m → ∃ g : List Bool → Regs w K × Mem w,
    M.run O fuel (setIn r extractCmd) m =
      (seqSub n (cntM (marks ℓ X))).map (fun bits => some ((g bits).1, (g bits).2, te)) ∧
    ∀ bits ∈ (seqSub n (cntM (marks ℓ X))).support,
      readArr n (g bits).2 = outArr ℓ X (θ (marks ℓ X) bits)
end SmallX
end
section
set_option autoImplicit false
namespace SmallX.PLay
open OblivRAMLib.CkPeel Finset
variable {n M : ℕ}
noncomputable def Qinv (Q : Fin n ↪ Fin M) (q : Fin M) : Option (Fin n) := by
  classical exact if h : ∃ i, Q i = q then some (Classical.choose h) else none
noncomputable def seqQ {β : Type} (hv : Fin n → Option β) (Q : Fin n ↪ Fin M) : Fin M → Option β :=
  fun q => (Qinv Q q).bind hv
variable {j : ℕ}
def bq (e : Fin M → Option (Bins j)) (q : Fin M) (t : Fin 2) : ℕ :=
  match e q with
  | some p => if t = 0 then p.1.val else p.2.val
  | none => 0
def st0 (e : Fin M → Option (Bins j)) : Fin M → ℕ := fun q => if (e q).isSome then 1 else 0
def stR (R : ℕ) (e : Fin M → Option (Bins j)) : Fin M → ℕ := iter (bq e) R (st0 e)
def rk (P : Fin M → Prop) [DecidablePred P] (q : Fin M) : ℕ := (univ.filter fun q' => q' < q ∧ P q').card
end SmallX.PLay
end
section
set_option autoImplicit false
namespace SmallX.PRank
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PScan
open SmallX.PPeel OblivRAMLib.CkPeel Finset
open SmallX.PLay (rk)
variable {w : ℕ}
variable {K : ℕ}
def holdI (st : Fin (2 ^ K) → ℕ) (y : Fin (2 ^ (K + 1))) : Prop := st (qOf y) = 2 + (tOf y).val
instance instFlatX15 (st : Fin (2 ^ K) → ℕ) (y : Fin (2 ^ (K + 1))) : Decidable (holdI st y) := by
  unfold holdI; infer_instance
end SmallX.PRank
end
section
set_option autoImplicit false
namespace SmallX.PDum
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PScan
open SmallX.PPeel SmallX.PRank Finset
open SmallX.PLay (rk)
variable {w : ℕ} {K : ℕ}
variable (st tg P : Fin (2 ^ K) → ℕ)
def occ (s : ℕ) : Prop := ∃ q, st q ≠ 0 ∧ tg q = s
noncomputable instance occDec (s : ℕ) : Decidable (occ st tg s) := Classical.propDecidable _
end SmallX.PDum
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack
variable {w : ℕ}
local instance instInhWPORP4 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
end SmallX.PORP
end
section
namespace OblivRAMLib2.ScanHT2
open OblivRAM OblivHT OblivRAMLib
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 960
def iP : Fin (960 + 3) := 3
def iI : Fin (960 + 3) := 4
def iV0 : Fin (960 + 3) := 5
def iV1 : Fin (960 + 3) := 6
def iV2 : Fin (960 + 3) := 7
def iF : Fin (960 + 3) := 8
def iA : Fin (960 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def two (w : ℕ) : Word w := Word.ofNat w 2
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatX16 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
def rd (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
end OblivRAMLib2.ScanHT2
end
section
namespace OblivRAMLib2.CLook4
open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2 hiding finL
variable {w : ℕ}
def iB0 : Fin (960 + 3) := 11
def iB1 : Fin (960 + 3) := 12
def iQ : Fin (960 + 3) := 13
def three (w : ℕ) : Word w := Word.ofNat w 3
def four (w : ℕ) : Word w := Word.ofNat w 4
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (four w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
structure Lay where
  j : ℕ
  T0 : ℕ
  S0 : ℕ
  SCR : ℕ
  sp : ℕ
def slotBase (L : Lay) (b0 b1 i : ℕ) : ℕ :=
  if i < 3 then L.T0 + 4 * (3 * b0 + i)
  else if i < 6 then (if b1 = b0 then L.SCR + 4 * (i - 3) else L.T0 + 4 * (3 * b1 + (i - 3)))
  else L.S0 + 4 * (i - 6)
def nS (L : Lay) : ℕ := L.sp + 6
def base (L : Lay) (r : Rg w) (i : ℕ) : ℕ := slotBase L (r iB0).val (r iB1).val i
def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w
instance instFlatX17 (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance
def afterC (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mtc r then one w else r iF)) iA (if mtc r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def binW (j : ℕ) (b : Fin (2 ^ j)) : Word w := Word.ofNat w b.val
def start (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update r iQ (r 2)) 2 (three w)) iP (Word.zero w)
def lstep (L : Lay) (r : Rg w) : Op w 960 :=
  if r 2 = three w then
    if (r iP).val = 0 then
      if (r iI).val < nS L then .read (base L r (r iI).val) (rd r iV0 1)
      else .sample 1 Nat.one_pos (fun _ => finL r)
    else if (r iP).val = 1 then .read (base L r (r iI).val + 1) (rd r iV1 2)
    else if (r iP).val = 2 then .read (base L r (r iI).val + 2) (rd r iV2 3)
    else .write (base L r (r iI).val) (if mtc r then Word.zero w else r iV0) (afterC r)
  else if (r iP).val = 0 then
    if r 2 = one w then
      .query (TwoChoice.hp0 (r 1)) (fun x =>
        Function.update (Function.update r iB0 (binW L.j (red w L.j x))) iP (Word.ofNat w 1))
    else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
        Function.update (Function.update r iB0 (binW L.j b)) iP (Word.ofNat w 1))
  else if r 2 = one w then
    .query (TwoChoice.hp1 (r 1)) (fun x => start (Function.update r iB1 (binW L.j (red w L.j x))))
  else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b => start (Function.update r iB1 (binW L.j b)))
end OblivRAMLib2.CLook4
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2
variable {w : ℕ}
structure BP (w : ℕ) where
  K : ℕ
  j : ℕ
  z : ℕ
  β : ℕ
  Zb : ℕ
  Hb : ℕ
  T0 : ℕ
  S0 : ℕ
  SB : ℕ
  c1 : Circ w
  c2 : Circ w
  c3 : Circ w
def wrapC (c : Circ w) (A : Rg w → Rg w) (r : Rg w) : Op w 960 :=
  match embedStep c r with
  | .halt => .sample 1 Nat.one_pos (fun _ => A r)
  | op => op
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.PLaw2
open Finset SmallX.PLay OblivRAMLib.CkPeel
section slots
variable {n m : ℕ} (s : Fin m → Option (Fin n))
  (hs : ∀ p q i, s p = some i → s q = some i → p = q)
def PlI (i : Fin n) : Prop := ∃ k, s k = some i
noncomputable instance instFlatX18 : DecidablePred (PlI s) := fun _ => Classical.dec _
include hs
end slots
section act
variable {n M j : ℕ} (R : ℕ) (hv : Fin n → Option (Bins j))
def actI [Nonempty (Fin n ↪ Fin M)] (i : Fin n) : Prop :=
  stR R (seqQ hv (Classical.arbitrary (Fin n ↪ Fin M))) (Classical.arbitrary (Fin n ↪ Fin M) i) = 1
end act
end SmallX.PLaw2
end
section
set_option autoImplicit false
namespace SmallX.PLaw2
open Finset SmallX.PLay OblivRAMLib.CkPeel OblivHT OblivRAM
open OblivHT2
variable {w n N m₁ j : ℕ}
section lat
variable (I : Fin n → Elem w) (F : Word w → Bins j) (R : ℕ) (hnN : n ≤ N)
  [Nonempty (Fin n ↪ Fin N)]
abbrev Gam := {γ : Equiv.Perm (Fin n) // ∀ i, ¬ actI (M := N) R (SmallX.hvec F I) i → γ i = i}
instance instFlatX19 : Nonempty (Gam I F R (N := N)) := ⟨⟨1, fun _ _ => rfl⟩⟩
noncomputable instance instFlatX20 : Fintype (Gam I F R (N := N)) := by classical exact Subtype.fintype _
end lat
abbrev FixT {m : ℕ} (x : Fin m → Elem w) : Type :=
  {π : Equiv.Perm (Fin m) // ∀ k, (x k).isSome = false → π k = k}
instance instFlatX21 {m : ℕ} (x : Fin m → Elem w) : Nonempty (FixT x) := ⟨⟨1, fun _ _ => rfl⟩⟩
end SmallX.PLaw2
end
section
namespace PerfORAM
open OblivCircuit Circ
def placeMap (m B S Q : ℕ) (a : ℕ) : ℕ :=
  if a < m then S + a else if a < m + B then Q + (a - m) else S + Q + m + B + a
theorem placeMap_inj (m B S Q : ℕ) (h : S + m ≤ Q ∨ Q + B ≤ S) : Function.Injective (placeMap m B S Q) := by
  intro a b hab
  unfold placeMap at hab
  split_ifs at hab <;> omega
end PerfORAM
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem uprob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ ω, E ω) :
    uprob E = 1 := by
  classical
  rw [uprob_eq, filter_true_of_mem (fun ω _ => h ω), card_univ]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp
theorem rdPre_cost (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).cost = 4 * n + 1 := by
  rw [rdPre, cost_append, cost_append, rdC1, rdC2, cntC_cost, sampC_cost]
  simp [rdC3, cost_cons, cost_nil, zeroGate]
  ring
theorem rdPre_arity (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).MaxArity 8 :=
  maxArity_append (maxArity_mono (cntC_arity _ _ _ _ _ _ _ _) (by norm_num))
    (maxArity_append (maxArity_mono (sampC_arity _ _ _ _ _ _) (by norm_num))
      (maxArity_cons (by simp [zeroGate]) (fun g hg => by simp at hg)))
theorem rdPre_sample (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (hn : n < 2 ^ w) :
    (rdPre w s n mark hs).MaxSample (2 ^ w) :=
  maxSample_append (maxSample_of_det Nat.one_le_two_pow (cntC_det _ _ _ _ _ _ _ _))
    (maxSample_append (maxSample_mono (sampC_sample _ _ _ _ _ _) hn.le)
      (maxSample_cons (by simp [zeroGate]; exact Nat.one_le_two_pow) (fun g hg => by simp at hg)))
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem card_rdA (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (r : ℕ)
    (B : Fin n → Bool) (hB : cnt B = r) :
    (univ.filter fun u : (rdPre w s n mark hs).Tape => rdA w s n mark hs u r = B).card =
      Fintype.card (rdC1 w s n mark hs).Tape *
        (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape) := by
  classical
  unfold rdA rdProj
  rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
    (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
  rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
    (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
  rw [card_samp _ _ _ _ _ _ r B hB]
def itag (w n₀ : ℕ) (i : ℕ) : Word w := if i < n₀ then wnat w 1 else Word.zero w
def imark (w : ℕ) (h : Word w) : Bool := decide (h.val ≠ 0)
theorem itag_mark {w n₀ : ℕ} (hw : 1 < 2 ^ w) (i : ℕ) :
    imark w (itag w n₀ i) = decide (i < n₀) := by
  unfold imark itag
  split_ifs with h
  · simp [h, wnat_val hw]
  · simp [h, Word.zero]
theorem intersperse_of_dist (hdist : DistStmt) (w s n₀ n₁ : ℕ) (hs : 0 < s)
    (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) := by
  set n := n₀ + n₁ with hndef
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro x y
    have hxy : ∀ f : Fin (n₀ + n₁) → Rec w s, f = y := fun f => funext fun i => by
      have := i.2; omega
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  have hw : 1 < 2 ^ w := by omega
  have hs1 : 0 < s + 1 := by omega
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w (s + 1) n hs1 (imark w) hn
  let c : Circuit (Word w) := expandC w s n (itag w n₀) ++
    (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact maxArity_append (maxArity_mono (expandC_arity _ _ _ _) (by norm_num))
      (maxArity_append (rdPre_arity _ _ _ _ _)
        (maxArity_append har (maxArity_mono (copyC_arity _) (by norm_num))))
  · exact maxSample_append (maxSample_of_det Nat.one_le_two_pow (expandC_det _ _ _ _))
      (maxSample_append (rdPre_sample _ _ _ _ _ hn)
        (maxSample_append (maxSample_of_det Nat.one_le_two_pow hdet)
          (maxSample_of_det Nat.one_le_two_pow (copyC_det _))))
  · show Circuit.cost (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) ≤ _
    rw [cost_append (expandC w s n (itag w n₀)), expandC_cost,
      cost_append (rdPre w (s + 1) n (imark w) hs1), rdPre_cost, cost_append cd, compressC_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 8 ≤ (2 : ℕ) ^ 1000 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [← hndef, h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 8 * (s * n) ≤ K * (s * n) := Nat.mul_le_mul_right _ hK
    have h4 : K * (s + 1) * n ≤ 2 * (K * (s * n)) := by
      have : K * n ≤ K * (s * n) := Nat.mul_le_mul_left _ hsn
      nlinarith
    nlinarith
  intro x y
  set m := firstBlock n₀ n₁ with hm
  let T := c.Tape
  have hmarks : ∀ x' : Fin n → Rec w s,
      (fun i => imark w (header hs1 (tagged x' (itag w n₀) i))) = m := by
    intro x'; funext i
    simp only [header, tagged, Fin.cons_zero]
    show imark w (itag w n₀ i) = _
    rw [itag_mark hw]; rfl
  have hcm : cnt m = n₀ := by
    unfold cnt
    simp only [m, firstBlock, decide_eq_true_eq]
    exact card_fin_lt _ _ (by omega)
  have hn₀ : n₀ ≤ n := by omega
  let A : T → Fin n → Bool := fun t =>
    rdA w (s + 1) n (imark w) hs1
      ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n)
        ((tapeAppend (expandC w s n (itag w n₀))
          (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)) t).2)).1) n₀
  have hcntA : ∀ t, cnt (A t) = n₀ := fun t => cnt_samp _ _ _ _ _ _ _ _ hn₀
  have hcount : ∀ (x' : Fin n → Rec w s) (t : T),
      countMarked (fun r => imark w (header hs1 r)) (tagged x' (itag w n₀)) =
        (univ.filter fun i => A t i = true).card := by
    intro x' t
    show cnt _ = cnt _
    rw [hmarks, hcm, hcntA]
  have hout : ∀ (x' : Fin n → Rec w s) (t : T),
      OptShuffle.output c t x' = x' ∘ σ m (A t) := by
    intro x' t
    unfold OptShuffle.output
    show readRecs w s n 0 (Circuit.run (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) t (loadRecs x')) = _
    rw [run_append (expandC w s n (itag w n₀)), run_expandC hs,
      run_append (rdPre w (s + 1) n (imark w) hs1), run_rdPre w (s + 1) n (imark w) hs1 hn,
      run_append cd, readRecs_compressC hs]
    rw [hmarks, hcm]
    have key : ∀ t3, readRecs w (s + 1) n 0 (cd.run t3 (loadRecsBits (tagged x' (itag w n₀)) (A t)))
        = tagged x' (itag w n₀) ∘ σ m (A t) := fun t3 => by
      have := (hσ _ (A t) (hcount x' t) t3).1; rwa [hmarks] at this
    rw [key]
    funext i j
    simp only [Function.comp, tagged, Fin.cons_succ]
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ (tagged x (itag w n₀)) (A t) (hcount x t) t0
    have h2 := h.2.2
    rw [h.1, hmarks] at h2
    funext i
    have h3 := h2 i
    simp only [Function.comp] at h3 ⊢
    rw [← h3]
    exact (congrFun (hmarks x) _).symm
  classical
  set K := Fintype.card (expandC w s n (itag w n₀)).Tape *
      ((Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape *
        (n₀.factorial * (n - n₀).factorial * Fintype.card (rdC3 w (s + 1) n).Tape)) *
          Fintype.card (cd ++ compressC w s n).Tape) with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos n₀
    have := Nat.factorial_pos (n - n₀)
    have : 0 < Fintype.card (expandC w s n (itag w n₀)).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w (s + 1) n).Tape := Fintype.card_pos
    have : 0 < Fintype.card (cd ++ compressC w s n).Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [hcm] at hB
    rw [card_filter_equiv_snd (tapeAppend (expandC w s n (itag w n₀))
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)))
      (fun v => rdA w (s + 1) n (imark w) hs1
        ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n) v).1) n₀ = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdPre w (s + 1) n (imark w) hs1)
      (cd ++ compressC w s n)) (fun u => rdA w (s + 1) n (imark w) hs1 u n₀ = B)]
    rw [card_rdA _ _ _ _ _ _ B hB]
  have step : uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun q : (Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) × T =>
        x ∘ ⇑(bP q.1 * σ m (A q.2)) = y) := by
    calc _ = uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
          x ∘ ⇑(bP (ω.1, ω.2.1) * σ m (A ω.2.2)) = y) := by
          congr 1; funext ω
          rw [hout, Equiv.Perm.coe_mul]
          rfl
      _ = _ := (uprob_equiv (Equiv.prodAssoc _ _ _) _).symm
  change uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) = _
  rw [step]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m bP bP_inj bP_pres bP_surj A (fun B => σ m B) hσ' K hA) x y
end OptShuffleAux
end
section
set_option autoImplicit false
namespace SmallX.PPlace
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
noncomputable def placeC (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S) :
    Circuit (Word w) :=
  renC (cmpC c0 m) (placeMap m B S Q) (placeMap_inj m B S Q hd) ++ fillC Q B (Word.zero w)
def tapeOf (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S)
    (t : (placeC c0 m B S Q hd).Tape) : c0.Tape :=
  tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 m) (PerfORAM.Circ.tapeAppend _ _ t).1)
theorem placeC_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (hd : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (t : (placeC c0 (s * n) B S Q hd).Tape) :
    Circuit.run (placeC c0 (s * n) B S Q hd) t mem =
      writeRecs mem S (OptShuffle.output c0 (tapeOf c0 (s * n) B S Q hd t) (readRecs w s n S mem)) := by
  classical
  have hinj := placeMap_inj (s * n) B S Q hd
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  set x := readRecs w s n S mem with hx
  set c1 := renC (cmpC c0 (s * n)) (placeMap (s * n) B S Q) hinj
  have hrun : Circuit.run (placeC c0 (s * n) B S Q hd) t mem =
      Circuit.run (fillC Q B (Word.zero w)) (PerfORAM.Circ.tapeAppend c1 _ t).2
        (Circuit.run c1 (PerfORAM.Circ.tapeAppend c1 _ t).1 mem) :=
    PerfORAM.Circ.run_append c1 _ t mem
  rw [hrun, run_fillC]
  funext a
  unfold writeRecs
  by_cases hf : Q ≤ a ∧ a < Q + B
  · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
  rw [if_neg hf]
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n))
      (PerfORAM.Circ.tapeAppend _ _ t).1 mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs x := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs tapeOf
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left, Nat.zero_add]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [c1, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem tapeOf_unif (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S) :
    (PMF.uniformOfFintype (placeC c0 m B S Q hd).Tape).map (tapeOf c0 m B S Q hd) =
      PMF.uniformOfFintype c0.Tape := by
  haveI : Nonempty c0.Tape := PerfORAM.tapeNe c0
  set c1 := renC (cmpC c0 m) (placeMap m B S Q) (placeMap_inj m B S Q hd)
  haveI : Nonempty c1.Tape := PerfORAM.tapeNe c1
  haveI : Nonempty (fillC Q B (Word.zero w)).Tape := PerfORAM.tapeNe _
  have e : tapeOf c0 m B S Q hd = (⇑((tapeRen _ _ (cmpC c0 m)).trans (tapeRen _ _ c0)) ∘ Prod.fst) ∘
      ⇑(PerfORAM.Circ.tapeAppend c1 (fillC Q B (Word.zero w))) := rfl
  rw [e]
  change (PMF.uniformOfFintype (Circuit.Tape (c1 ++ fillC Q B (Word.zero w)))).map _ = _
  rw [PerfORAM.map_uniform_equiv, ← PMF.map_comp, PerfORAM.uniform_map_fst]
  have := PerfORAM.map_uniform_equiv ((tapeRen (placeMap m B S Q) (placeMap_inj m B S Q hd)
    (cmpC c0 m)).trans (tapeRen _ _ c0)) id
  rw [PMF.map_id] at this
  exact this
theorem placeC_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (hd : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) :
    PerfORAM.RunD (placeC c0 (s * n) B S Q hd) mem =
      (PMF.uniformOfFintype c0.Tape).map (fun t =>
        writeRecs mem S (OptShuffle.output c0 t (readRecs w s n S mem))) := by
  haveI : Nonempty c0.Tape := PerfORAM.tapeNe c0
  unfold PerfORAM.RunD
  have : (fun t => Circuit.run (placeC c0 (s * n) B S Q hd) t mem) =
      (fun t => writeRecs mem S (OptShuffle.output c0 t (readRecs w s n S mem))) ∘
        tapeOf c0 (s * n) B S Q hd := by
    funext t; exact placeC_run c0 s n B S Q hs hB hd mem hz t
  rw [this, ← PMF.map_comp, tapeOf_unif]
theorem placeC_res (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S)
    (hB : c0.cost ≤ B) (K M : ℕ) (hK : c0.MaxArity K) (hK1 : 1 ≤ K) (hM : c0.MaxSample M)
    (hM1 : 1 ≤ M) :
    (placeC c0 m B S Q hd).MaxArity K ∧ (placeC c0 m B S Q hd).MaxSample M ∧
    (placeC c0 m B S Q hd).cost ≤ 2 * B ∧
    (placeC c0 m B S Q hd).length ≤ c0.length + B ∧
    ∀ g ∈ placeC c0 m B S Q hd, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨
      (Q ≤ g.addr i ∧ g.addr i < Q + B) := by
  have hinj := placeMap_inj m B S Q hd
  have hlt : ∀ g ∈ cmpC c0 m, ∀ i, g.addr i < m + B := by
    intro g hg i; have := cmpC_addr_lt c0 m g hg i; omega
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, ?_, fun g hg i => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity hK _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans hK1
  · rcases List.mem_append.mp hg with hg | hg
    · exact renC_sample (renC_sample hM _ _) _ _ g hg
    · rw [fillC_det _ _ _ g hg]; exact hM1
  · unfold placeC
    rw [PerfORAM.Circ.cost_append, fillC_cost, renC_cost, cmpC_cost]; omega
  · unfold placeC
    rw [List.length_append, renC_length, cmpC_length]
    simp [fillC]
  · rcases List.mem_append.mp hg with hg | hg
    · simp only [renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      have e : (renGate g' _ hinj).addr i = placeMap m B S Q (g'.addr i) := rfl
      rw [e]; unfold placeMap; split_ifs <;> omega
    · have := fillC_addr _ _ _ g hg i; omega
theorem map_apply_toReal {Ω Y : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → Y) (y : Y) :
    (((PMF.uniformOfFintype Ω).map f) y).toReal = uprob (fun ω => f ω = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  have : ∀ ω, (if y = f ω then (Fintype.card Ω : ENNReal)⁻¹ else 0) =
      if ω ∈ Finset.univ.filter (fun ω => f ω = y) then (Fintype.card Ω : ENNReal)⁻¹ else 0 := by
    intro ω; by_cases h : f ω = y <;> simp [h, eq_comm]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold uprob
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]
theorem map_of_uprob {Ω Ω' Y : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (f : Ω → Y) (g : Ω' → Y) (h : ∀ y, uprob (fun ω => f ω = y) = uprob (fun ω => g ω = y)) :
    (PMF.uniformOfFintype Ω).map f = (PMF.uniformOfFintype Ω').map g := by
  ext y
  have h1 := map_apply_toReal f y
  have h2 := map_apply_toReal g y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, h2, h y]
end SmallX.PPlace
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
def prune (c : Circuit W) : Circuit W := c.filter fun g => g.k ≠ 0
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
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem decElem_encElem (hw : 1 ≤ w) (x : Elem w) : decElem (encElem x) = x := by
  have h1 : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat, Word.zero] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  rcases x with _ | ⟨k, v⟩
  · unfold decElem encElem; rw [if_neg (Ne.symm h1)]
  · unfold decElem encElem; simp
instance instNeTapeBM5 (c : Circ w) : Nonempty c.Tape := PerfORAM.tapeNe c
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem one_ne_zero_w (hw : 1 ≤ w) : Word.ofNat w 1 ≠ Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [Word.ofNat, Word.zero] at this
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
  exact absurd this (by norm_num)
instance instNeTapeBM8 (c : Circ w) : Nonempty c.Tape := PerfORAM.tapeNe c
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
structure BLay (P : BP w) (n m₁ : ℕ) : Prop where
  hS0 : P.S0 = 3 * 2 ^ P.j
  hSB : P.SB = 3 * n
  hT0 : P.T0 = P.SB + 3 * (2 ^ P.K - P.S0)
  hZb : P.Zb = P.T0 + 4 * (P.S0 + 3)
  hHb : P.Hb = P.Zb + 3 * 2 ^ P.K + 1
  hjK : 3 * 2 ^ P.j + m₁ ≤ 2 ^ P.K
  hnK : n ≤ 2 ^ P.K
end SmallX.BM
end
section
namespace OptCompactLib
open OblivCircuit
instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩
end OptCompactLib
end
section
namespace OblivRAMLib.CExt
def markF (n : ℕ) (y : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 0 < r ∧ y (r - 1) % 2 = 0 ∧ y (r - 1) < 2 * n ∧ y r = y (r - 1) + 1 then 2 * n else y r
end OblivRAMLib.CExt
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
structure CG (W : Type) where
  t : ℕ
  src : List ℕ
  φ : W → List W → W
noncomputable def cellC (g : CG W) : Circuit W :=
  opC (g.t :: g.src).dedup (List.nodup_dedup _)
    (fun mem x => if x = g.t then g.φ (mem g.t) (g.src.map mem) else mem x)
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
noncomputable def passC (gs : List (CG W)) : Circuit W := seqC (gs.map cellC)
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
section Extract
variable {w : ℕ}
def wN (w m : ℕ) : Word w := OblivRAM.Word.ofNat w m
theorem wN_val {m : ℕ} (h : m < 2 ^ w) : (wN w m).val = m := Nat.mod_eq_of_lt h
end Extract
end OblivRAMLib.CExt
end
section
namespace OblivRAMLib.CkWin
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
def cl (d p j : ℕ) : ℕ := 16 * p + j + d
end OblivRAMLib.CkWin
end
section
namespace OblivRAMLib.CkLevel
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib.CkPeel
variable {w : ℕ}
theorem pos_split {n p : ℕ} (hp : p < 2 * n) : ∃ (i : Fin n) (t : Fin 2), p = 2 * i + t :=
  ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by simp; omega⟩
theorem card_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      (Finset.univ.filter fun x : Fin n × Fin 2 => P (2 * x.1 + x.2)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2 * (x.1 : ℕ) + x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨by have := x.1.2; have := x.2.2; omega, hx⟩
  · intro x _ y _ h
    have h1 : (x.1 : ℕ) = y.1 := by have := x.2.2; have := y.2.2; omega
    have h2 : (x.2 : ℕ) = y.2 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨i, t, rfl⟩ := pos_split hp.1
    exact ⟨(i, t), by simp [hp.2], rfl⟩
def gz : Word w := Word.zero w
def heavyB (N p : ℕ) (l : List (Word w)) : Prop :=
  ∃ a < 4, 3 ≤ p + a ∧ p + a < N ∧ l.getD a gz = l.getD 3 gz ∧ l.getD (a + 3) gz = l.getD 3 gz
instance instFlatX22 (N p : ℕ) (l : List (Word w)) : Decidable (heavyB N p l) := by
  unfold heavyB; infer_instance
end OblivRAMLib.CkLevel
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkWin
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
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
variable {w : ℕ}
open OblivRAMLib.CkLevel
end OblivRAMLib.CkPos
end
section
namespace OblivRAMLib2.Embed3
open OblivRAM OblivRAMLib
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def iGh : Fin (960 + 3) := 960
def idx (r : Regs w 960) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (960 + 3) := ⟨(3 + j) % 963, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Regs w 960) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def rho0 (g : G w) : Fin g.m := ⟨0, g.m_pos⟩
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def embed (c : Circ w) : Machine w 960 where
  step r :=
    match gateAt c (idx r) with
    | none => .halt
    | some g =>
      if hj : (r iJ).val < g.k then
        .read (g.addr ⟨(r iJ).val, hj⟩)
          (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
            (Word.ofNat w ((r iJ).val + 1)))
      else if hj2 : (r iJ).val < 2 * g.k then
        .write (g.addr ⟨(r iJ).val - g.k, by omega⟩)
          (g.f (vals r g.k) (rho0 g) ⟨(r iJ).val - g.k, by omega⟩)
          (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
      else .sample 1 Nat.one_pos (fun _ => Function.update (Function.update (Function.update r iG
          (Word.ofNat w ((idx r + 1) % 2 ^ w))) iGh (Word.ofNat w ((idx r + 1) / 2 ^ w))) iJ
          (Word.ofNat w 0))
end OblivRAMLib2.Embed3
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxMach
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w K : ℕ}
def hph : Fin (960 + 3) := 20
def hc : Fin (960 + 3) := 21
def hk : Fin (960 + 3) := 22
def hb0 : Fin (960 + 3) := 23
def hb1 : Fin (960 + 3) := 24
def zR : Rg w := fun _ => Word.zero w
def hS (i : ℕ) : Rg w := Function.update zR hc (Word.ofNat w i)
def hstep (n d j : ℕ) (r : Rg w) : Op w 960 :=
  if (r hph).val = 0 then
    if (r hc).val < n then
      .read (3 * (r hc).val + 1) (fun v => Function.update (Function.update r hk v) hph
        (Word.ofNat w 1))
    else .sample 1 Nat.one_pos (fun _ => Function.update r 0 (CLook4.three w))
  else if (r hph).val = 1 then
    .query (TwoChoice.hp0 (r hk)) (fun x => Function.update (Function.update r hb0
      (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 2))
  else if (r hph).val = 2 then
    .query (TwoChoice.hp1 (r hk)) (fun x => Function.update (Function.update r hb1
      (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 3))
  else if (r hph).val = 3 then
    .write (CkWin.cl d (2 * (r hc).val) 5) (r hb0) (Function.update r hph (Word.ofNat w 4))
  else .write (CkWin.cl d (2 * (r hc).val + 1) 5) (r hb1) (hS ((r hc).val + 1))
def cleanup (r : Rg w) : Rg w := fun i =>
  if i = 2 then two w
  else if i = iP ∨ i = iI ∨ i = iF ∨ i = iGh ∨ i = iJ ∨ i = iG then Word.zero w else r i
def wrapOp (r : Rg w) : Op w 960 → Op w 960
  | .halt => .sample 1 Nat.one_pos (fun _ => cleanup r)
  | op => op
def cM (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) : Machine w 960 where
  step r := if r 2 = two w then .halt
    else if r 0 = one w then CLook4.lstep Ly r
    else if r 0 = two w then wrapOp r ((embed cE).step r)
    else if r 0 = CLook4.three w then wrapOp r ((embed cB).step r)
    else hstep n d j r
end OblivRAMLib2.CkxMach
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel
variable {w : ℕ}
theorem runD_passC_append (gs hs : List (CG (Word w))) (mem : ℕ → Word w) :
    runD (passC (gs ++ hs)) mem = runD (passC hs) (runD (passC gs) mem) := by
  simp only [passC, List.map_append, seqC, List.flatten_append]; rw [runD_append]
def accG (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (j : ℕ) : CG (Word w) :=
  ⟨a, [src j], fun old l => F j old (l.getD 0 gz)⟩
noncomputable def accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    Circuit (Word w) := passC ((List.range K).map (accG a src F))
def accF (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (mem : ℕ → Word w) :
    ℕ → Word w
  | 0 => mem a
  | j + 1 => F j (accF a src F mem j) (mem (src j))
theorem acc_spec (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w)
    (mem : ℕ → Word w) : ∀ K, (∀ j < K, src j ≠ a) →
    runD (accC a src F K) mem a = accF a src F mem K ∧
      ∀ x, x ≠ a → runD (accC a src F K) mem x = mem x
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | K + 1, hsrc => by
    obtain ⟨h1, h2⟩ := acc_spec a src F mem K (fun j hj => hsrc j (by omega))
    unfold accC
    rw [List.range_succ, List.map_append, runD_passC_append, List.map_singleton,
      runD_passC_cons]
    have e0 : ∀ m : ℕ → Word w, runD (passC ([] : List (CG (Word w)))) m = m := fun m => rfl
    rw [e0, runD_cellC]
    unfold accC at h1 h2
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [accG, Function.update_self, List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [h1, h2 _ (hsrc K (by omega))]; rfl
    · simp only [accG]; rw [Function.update_of_ne hx, h2 x hx]
theorem cost_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).cost ≤ 2 * K := by
  have := cost_passC (W := Word w) ((List.range K).map (accG a src F)) (B := 2)
    (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])
  simp only [List.length_map, List.length_range] at this; unfold accC; linarith
theorem det_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).Deterministic := det_passC _
theorem arity_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).MaxArity 8 :=
  arity_passC _ (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])
def cntF : ℕ → Word w → Word w → Word w := fun j old v =>
  wN w ((if j = 0 then 0 else old.val) + (if v = wN w 1 then 1 else 0))
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel
variable {w : ℕ}
def rkB (B : ℕ → Bool) (k : ℕ) : ℕ := ((Finset.range k).filter fun k' => B k' = true).card
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivRAMLib2.SecXComb
theorem rkB_succ (B : ℕ → Bool) (k : ℕ) :
    rkB B (k + 1) = rkB B k + (if B k = true then 1 else 0) := by
  unfold rkB
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
theorem count_take_succ (bs : List Bool) (k : ℕ) :
    (bs.take (k + 1)).count true = (bs.take k).count true + (if bs.getD k false = true then 1 else 0) := by
  rw [List.take_add_one, List.count_append]
  by_cases hk : k < bs.length
  · rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, Option.getD_some]
    cases bs[k] <;> simp
  · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    simp
theorem rkB_take (bs : List Bool) : ∀ k, rkB (fun k => bs.getD k false) k = (bs.take k).count true
  | 0 => by simp [rkB]
  | k + 1 => by rw [rkB_succ, count_take_succ, rkB_take bs k]
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def markF (v : Word w) : Bool := decide (v = wN w 1)
noncomputable def c0D (hdist : OptShuffleAux.DistStmt) (w L : ℕ) : Circuit (Word w) :=
  if h : L < 2 ^ w then Classical.choose (hdist w 4 L (by norm_num) (markF (w := w)) h) else []
noncomputable def σD (hdist : OptShuffleAux.DistStmt) (w L : ℕ) :
    (Fin L → Bool) → (Fin L → Bool) → Equiv.Perm (Fin L) :=
  if h : L < 2 ^ w then
    Classical.choose (Classical.choose_spec (hdist w 4 L (by norm_num) (markF (w := w)) h)).2.2.2
  else fun _ _ => 1
theorem c0D_spec (hdist : OptShuffleAux.DistStmt) (L : ℕ) (h : L < 2 ^ w) :
    (c0D hdist w L).Deterministic ∧ (c0D hdist w L).MaxArity 8 ∧
      (c0D hdist w L).cost ≤ 2 ^ 1000 * 4 * L ∧
      ∀ (x : Fin L → Rec w 4) (A : Fin L → Bool),
        OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x =
          (Finset.univ.filter fun i => A i = true).card →
        ∀ t : (c0D hdist w L).Tape,
          readRecs w 4 L 0 ((c0D hdist w L).run t (OptCompact.loadRecsBits x A)) =
              x ∘ σD hdist w L (fun i => markF (OptCompact.header (by norm_num : 0 < 4) (x i))) A ∧
          OptCompact.IsDistribution (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x A
            (readRecs w 4 L 0 ((c0D hdist w L).run t (OptCompact.loadRecsBits x A))) := by
  have hs := Classical.choose_spec (hdist w 4 L (by norm_num) (markF (w := w)) h)
  have hσ := Classical.choose_spec hs.2.2.2
  unfold c0D σD; rw [dif_pos h, dif_pos h]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hσ⟩
def Ab (L : ℕ) (bits : List Bool) : Fin L → Bool := fun q => bits.getD q.val false
def xMk {L : ℕ} (mk : Fin L → Bool) : Fin L → Rec w 4 :=
  fun t _ => if mk t then wN w 1 else Word.zero w
theorem card_Ab (L : ℕ) (bits : List Bool) (hL : bits.length ≤ L) :
    (Finset.univ.filter fun i : Fin L => Ab L bits i = true).card = bits.count true := by
  have e := CkShrink.rkB_take bits L
  unfold CkShrink.rkB at e
  rw [List.take_of_length_le hL] at e
  rw [← e, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if bits.getD i false = true then 1 else 0) L
theorem σD_marks (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (L : ℕ) (h : L < 2 ^ w)
    (mk : Fin L → Bool) (A : Fin L → Bool)
    (hc : (Finset.univ.filter fun t => mk t = true).card = (Finset.univ.filter fun i => A i = true).card)
    (i : Fin L) : mk (σD hdist w L mk A i) = A i := by
  obtain ⟨hdet, -, -, hsp⟩ := c0D_spec hdist L h
  have : Nonempty (c0D hdist w L).Tape := PerfORAM.tapeNe _
  have hone : wN w 1 ≠ Word.zero w := SmallX.BM.one_ne_zero_w hw
  have hmk : (fun i => markF (OptCompact.header (by norm_num : 0 < 4) ((xMk (w := w) mk) i))) = mk := by
    funext t; unfold markF xMk OptCompact.header
    by_cases ht : mk t <;> simp [ht, hone.symm]
  have hcnt : OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r))
      (xMk (w := w) mk) = (Finset.univ.filter fun i => A i = true).card := by
    unfold OptCompact.countMarked
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← congrFun hmk t]
  obtain ⟨h1, -, h2⟩ := hsp (xMk mk) A hcnt (Classical.arbitrary _)
  rw [hmk] at h1
  have := h2 i
  rw [h1] at this
  simpa [Function.comp_apply, ← congrFun hmk (σD hdist w L mk A i)] using this
theorem getD_true_lt (bits : List Bool) (k : ℕ) (h : bits.getD k false = true) : k < bits.length := by
  by_contra hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h
end SmallX.EX
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w K : ℕ}
theorem run_prefix {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (f + k) r m =
      (M.run O f r' m').map (Option.map fun x => (x.1, x.2.1, t ++ x.2.2)) := by
  induction h with
  | refl r m =>
    intro f
    simp only [add_zero, List.nil_append]
    have : (Option.map fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
def bitW (b : Bool) : Word w := OblivRAMLib.CExt.wN w (if b then 1 else 0)
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM PerfORAM.Circ SmallX.PPlace SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem placeC_runG (c0 : Circuit (Word w)) (m B S Q : ℕ) (hB : c0.cost ≤ B)
    (hd : S + m ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = OblivCircuit.Word.zero w) (t : (placeC c0 m B S Q hd).Tape) :
    Circuit.run (placeC c0 m B S Q hd) t mem = fun a =>
      if S ≤ a ∧ a < S + m then
        Circuit.run c0 (tapeOf c0 m B S Q hd t)
          (fun b => if b < m then mem (S + b) else OblivCircuit.Word.zero w) (a - S)
      else mem a := by
  classical
  have hinj := placeMap_inj m B S Q hd
  have hlt : ∀ g ∈ cmpC c0 m, ∀ i, g.addr i < m + B := by
    intro g hg i; have := cmpC_addr_lt c0 m g hg i; omega
  set c1 := renC (cmpC c0 m) (placeMap m B S Q) hinj
  have hrun : Circuit.run (placeC c0 m B S Q hd) t mem =
      Circuit.run (fillC Q B (OblivCircuit.Word.zero w)) (PerfORAM.Circ.tapeAppend c1 _ t).2
        (Circuit.run c1 (PerfORAM.Circ.tapeAppend c1 _ t).1 mem) :=
    PerfORAM.Circ.run_append c1 _ t mem
  rw [hrun, run_fillC]
  funext a
  by_cases hf : Q ≤ a ∧ a < Q + B
  · rw [if_pos hf, if_neg (by omega)]
    exact (hz a hf.1 hf.2).symm
  rw [if_neg hf]
  by_cases hA : S ≤ a ∧ a < S + m
  · rw [if_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < m := by omega
    have e1 := congrFun (run_renC_img (placeMap m B S Q) hinj (cmpC c0 m)
      (PerfORAM.Circ.tapeAppend _ _ t).1 mem) b
    have hpb : placeMap m B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    rw [e1, cmpC_spec c0 m (OblivCircuit.Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    rw [show S + b - S = b by omega]
    unfold tapeOf
    congr 1
    funext b'
    by_cases h : b' < m
    · simp [placeMap, h]
    · simp [h]
  · rw [if_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [c1, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem runD_placeC (c0 : Circuit (Word w)) (hdet : c0.Deterministic) (m B S Q : ℕ)
    (hd : S + m ≤ Q ∨ Q + B ≤ S) : (placeC c0 m B S Q hd).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact renC_det (renC_det hdet _ _) _ _ g hg
  · exact fillC_det _ _ _ g hg
def srcE (T0 a : ℕ) : ℕ := T0 + 4 * (a / 3) + a % 3
def cpE (n T0 : ℕ) : List OptShuffleAux.CP :=
  (List.range (3 * n)).filterMap fun a =>
    if h : srcE T0 a ≠ a then some ⟨(srcE T0 a, a), h⟩ else none
theorem mem_cpE (n T0 : ℕ) (hT : 3 * n ≤ T0) (p : OptShuffleAux.CP) :
    p ∈ cpE n T0 ↔ ∃ a, a < 3 * n ∧ p.1 = (srcE T0 a, a) := by
  unfold cpE
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    split_ifs at hp with h
    · cases hp; exact ⟨a, List.mem_range.1 ha, rfl⟩
  · rintro ⟨a, ha, hp⟩
    refine ⟨a, List.mem_range.2 ha, ?_⟩
    rw [dif_pos (by unfold srcE; omega)]
    congr 1; exact Subtype.ext hp.symm
theorem cpE_safe (n T0 : ℕ) (hT : 3 * n ≤ T0) : OptShuffleAux.Safe (cpE n T0) := by
  have h1 : (cpE n T0).Pairwise (fun p q => p.1.2 < q.1.2) := by
    unfold cpE
    apply List.Pairwise.filterMap (R := fun a b => a < b)
    · intro a b hab x hx y hy
      split_ifs at hx hy with h1 h2
      cases hx; cases hy
      exact hab
    · exact List.pairwise_lt_range
  unfold OptShuffleAux.Safe
  refine h1.imp_of_mem ?_
  intro p q hp hq hpq
  obtain ⟨a, ha, hpa⟩ := (mem_cpE n T0 hT p).1 hp
  obtain ⟨b, hb, hqb⟩ := (mem_cpE n T0 hT q).1 hq
  rw [hpa, hqb] at hpq ⊢
  simp only [srcE] at hpq ⊢
  omega
noncomputable def cpEC (n T0 : ℕ) : Circuit (Word w) := OptShuffleAux.copyC (cpE n T0)
theorem cpEC_run (n T0 : ℕ) (hT : 3 * n ≤ T0) (t : (cpEC (w := w) n T0).Tape) (mem : ℕ → Word w) :
    Circuit.run (cpEC n T0) t mem = fun a => if a < 3 * n then mem (srcE T0 a) else mem a := by
  funext a
  split_ifs with h
  · have hp : (⟨(srcE T0 a, a), by unfold srcE; omega⟩ : OptShuffleAux.CP) ∈ cpE n T0 :=
      (mem_cpE n T0 hT _).2 ⟨a, h, rfl⟩
    exact OptShuffleAux.run_copyC_dst (W := Word w) (cpE n T0) (cpE_safe n T0 hT) t mem _ hp
  · apply OptShuffleAux.run_copyC_other
    intro p hp
    obtain ⟨b, hb, hpb⟩ := (mem_cpE n T0 hT p).1 hp
    rw [hpb]; simp only; omega
theorem cpEC_det (n T0 : ℕ) : (cpEC (w := w) n T0).Deterministic := OptShuffleAux.copyC_det _
noncomputable def cE1 (L T0 aC : ℕ) : Circuit (Word w) :=
  CkShrink.accC aC (fun t => T0 + 4 * t) CkShrink.cntF L
theorem acc_cnt (L T0 aC : ℕ) (hL : L < 2 ^ w) (mem : ℕ → Word w) :
    ∀ K, K + 1 ≤ L → (CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1)).val =
      ((Finset.range (K + 1)).filter fun t => mem (T0 + 4 * t) = wN w 1).card := by
  intro K
  induction K with
  | zero =>
    intro _
    simp only [CkShrink.accF, CkShrink.cntF, if_true, zero_add]
    rw [wN_val (by split_ifs <;> omega)]
    by_cases h : mem (T0 + 4 * 0) = wN w 1
    · rw [if_pos h]; simp only [mul_zero, add_zero] at h; simp [Finset.filter_singleton, h]
    · rw [if_neg h]; simp only [mul_zero, add_zero] at h; simp [Finset.filter_singleton, h]
  | succ K ih =>
    intro hK
    have ih' := ih (by omega)
    have e1 : CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1 + 1) =
        CkShrink.cntF (K + 1) (CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1))
          (mem (T0 + 4 * (K + 1))) := rfl
    rw [e1]
    simp only [CkShrink.cntF, if_neg (show K + 1 ≠ 0 by omega)]
    rw [ih', Finset.range_add_one (n := K + 1), Finset.filter_insert]
    have hle := Finset.card_le_card (Finset.filter_subset (fun t => mem (T0 + 4 * t) = wN w 1)
      (Finset.range (K + 1)))
    simp only [Finset.card_range] at hle
    by_cases h : mem (T0 + 4 * (K + 1)) = wN w 1
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp), wN_val (by omega)]
    · rw [if_neg h, if_neg h, wN_val (by omega)]; simp
theorem cE1_spec (L T0 aC : ℕ) (hL : L < 2 ^ w) (hL1 : 1 ≤ L) (ha : ∀ t < L, T0 + 4 * t ≠ aC)
    (mem : ℕ → Word w) :
    (OptCompactLib.runD (cE1 L T0 aC) mem aC).val =
        (Finset.univ.filter fun t : Fin L => mem (T0 + 4 * t.val) = wN w 1).card ∧
      ∀ x, x ≠ aC → OptCompactLib.runD (cE1 L T0 aC) mem x = mem x := by
  obtain ⟨h1, h2⟩ := CkShrink.acc_spec aC (fun t => T0 + 4 * t) CkShrink.cntF mem L ha
  refine ⟨?_, h2⟩
  unfold cE1; rw [h1]
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  rw [acc_cnt (K + 1) T0 aC hL mem K le_rfl, Finset.card_filter, Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun i => if mem (T0 + 4 * i) = wN w 1 then 1 else 0) (K + 1)).symm
noncomputable def cE2 (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) : Circuit (Word w) :=
  fillC QW BW (OblivCircuit.Word.zero w) ++ (fillC (T0 + 4 * L + n) (L - n) (OblivCircuit.Word.zero w) ++
    ((if hd : T0 + (4 * L + L) ≤ QW then PerfORAM.prune (placeC (c0D hdist w L) (4 * L + L) BW T0 QW (Or.inl hd))
      else []) ++ cpEC n T0))
theorem runD_prune : ∀ (c : Circuit (Word w)) (mem : ℕ → Word w),
    OptCompactLib.runD (PerfORAM.prune c) mem = OptCompactLib.runD c mem
  | [], _ => rfl
  | g :: c, mem => by
    by_cases hg : g.k = 0
    · have e : PerfORAM.prune (g :: c) = PerfORAM.prune c := by simp [PerfORAM.prune, hg]
      rw [e, runD_prune c mem]
      show _ = OptCompactLib.runD c (g.apply mem ⟨0, g.m_pos⟩)
      rw [PerfORAM.apply_k0 g hg]
    · have e : PerfORAM.prune (g :: c) = g :: PerfORAM.prune c := by simp [PerfORAM.prune, hg]
      rw [e]
      show OptCompactLib.runD (PerfORAM.prune c) _ = OptCompactLib.runD c _
      exact runD_prune c _
theorem det_app {c₁ c₂ : Circuit (Word w)} (h₁ : c₁.Deterministic) (h₂ : c₂.Deterministic) :
    (c₁ ++ c₂).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg
theorem cE2_det (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w) :
    (cE2 (w := w) hdist n L T0 QW BW).Deterministic := by
  unfold cE2
  refine det_app (fillC_det _ _ _) (det_app (fillC_det _ _ _) (det_app ?_ (cpEC_det _ _)))
  split_ifs
  · exact fun g hg => runD_placeC _ (c0D_spec hdist L hL).1 _ _ _ _ _ g (PerfORAM.mem_prune hg)
  · intro g hg; simp at hg
theorem runD_fill (lo len : ℕ) (mem : ℕ → Word w) :
    OptCompactLib.runD (fillC lo len (OblivCircuit.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivCircuit.Word.zero w else mem a := by
  rw [← OptCompactLib.run_eq_runD _ (fillC_det _ _ _) (tapeNe _).some, run_fillC]
theorem wN_zero : wN w 0 = OblivCircuit.Word.zero w := Fin.ext (Nat.zero_mod _)
theorem cE2_out (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w)
    (hnL : n ≤ L) (hT : 3 * n ≤ T0) (hQ : T0 + (4 * L + L) ≤ QW) (hB : 2 ^ 1000 * 4 * L ≤ BW)
    (mem : ℕ → Word w) (bits : List Bool) (hlen : bits.length = n)
    (hbits : ∀ q, q < n → mem (T0 + 4 * L + q) = CkxM.bitW (bits.getD q false))
    (hc : (Finset.univ.filter fun t : Fin L => mem (T0 + 4 * t.val) = wN w 1).card = bits.count true)
    (p : Fin n) (c : ℕ) (hc3 : c < 3) :
    OptCompactLib.runD (cE2 hdist n L T0 QW BW) mem (3 * p.val + c) =
      mem (T0 + 4 * (σD hdist w L (fun t => markF (mem (T0 + 4 * t.val))) (Ab L bits)
        (Fin.castLE hnL p)).val + c) := by
  obtain ⟨hdet, -, hcost, hsp⟩ := c0D_spec hdist L hL
  unfold cE2
  rw [dif_pos hQ, OptCompactLib.runD_append, OptCompactLib.runD_append, OptCompactLib.runD_append,
    runD_fill, runD_fill, runD_prune]
  set m2 : ℕ → Word w := fun a => if T0 + 4 * L + n ≤ a ∧ a < T0 + 4 * L + n + (L - n) then
    OblivCircuit.Word.zero w else
    (if QW ≤ a ∧ a < QW + BW then OblivCircuit.Word.zero w else mem a) with hm2
  have hz : ∀ a, QW ≤ a → a < QW + BW → m2 a = OblivCircuit.Word.zero w := by
    intro a h1 h2; simp only [hm2]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  set t0 := (tapeNe (placeC (c0D hdist w L) (4 * L + L) BW T0 QW (Or.inl hQ))).some
  rw [← OptCompactLib.run_eq_runD _ (runD_placeC _ hdet _ _ _ _ _) t0,
    placeC_runG _ _ _ _ _ (by omega) _ m2 hz t0,
    ← OptCompactLib.run_eq_runD _ (cpEC_det _ _) (tapeNe _).some, cpEC_run n T0 hT]
  have hp := p.2
  simp only
  rw [if_pos (by omega)]
  have hsrc : srcE T0 (3 * p.val + c) = T0 + (4 * p.val + c) := by unfold srcE; omega
  rw [hsrc, if_pos (by omega), show T0 + (4 * p.val + c) - T0 = 4 * p.val + c by omega]
  set x := readRecs w 4 L T0 mem with hx
  set A := Ab L bits
  have hview : (fun b => if b < 4 * L + L then m2 (T0 + b) else OblivCircuit.Word.zero w) =
      OptCompact.loadRecsBits x A := by
    funext b
    unfold OptCompact.loadRecsBits
    by_cases hb1 : b < 4 * L
    · rw [if_pos (by omega), dif_neg (by omega)]
      simp only [hm2]
      rw [if_neg (by omega), if_neg (by omega)]
      unfold loadRecs
      rw [dif_pos hb1]
      simp only [hx, readRecs]
      congr 1; omega
    · by_cases hb2 : b < 4 * L + n
      · rw [if_pos (by omega), dif_pos ⟨by omega, by omega⟩]
        simp only [hm2]
        rw [if_neg (by omega), if_neg (by omega)]
        have := hbits (b - 4 * L) (by omega)
        rw [show T0 + 4 * L + (b - 4 * L) = T0 + b by omega] at this
        rw [this]
        simp only [A, Ab, CkxM.bitW]
        cases bits.getD (b - 4 * L) false
        · exact wN_zero
        · rfl
      · by_cases hb3 : b < 4 * L + L
        · rw [if_pos hb3, dif_pos ⟨by omega, by omega⟩]
          simp only [hm2]
          rw [if_pos ⟨by omega, by omega⟩]
          have hf : bits.getD (b - 4 * L) false = false := by
            cases h : bits.getD (b - 4 * L) false
            · rfl
            · exact absurd (getD_true_lt bits _ h) (by omega)
          simp only [A, Ab, hf]
          rfl
        · rw [if_neg hb3, dif_neg (by omega)]
          unfold loadRecs; rw [dif_neg (by omega)]
  rw [hview]
  have hmk : (fun i => markF (OptCompact.header (by norm_num : 0 < 4) (x i))) =
      fun t : Fin L => markF (mem (T0 + 4 * t.val)) := by
    funext t; simp [hx, readRecs, OptCompact.header]
  have hcnt : OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x =
      (Finset.univ.filter fun i => A i = true).card := by
    rw [card_Ab L bits (by omega), ← hc]
    unfold OptCompact.countMarked
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [congrFun hmk t]; simp [markF]
  obtain ⟨h1, -⟩ := hsp x A hcnt (tapeOf _ _ _ _ _ _ t0)
  have e := congrFun (congrFun h1 (Fin.castLE hnL p)) ⟨c, by omega⟩
  simp only [readRecs, Function.comp_apply, zero_add, Fin.val_castLE] at e
  rw [e, hmk]
  simp only [hx, readRecs]
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.BM
variable {w : ℕ}
def AddrLt (c : Circ w) (B : ℕ) : Prop := ∀ g ∈ c, ∀ i, g.addr i < B
theorem addr_append {c₁ c₂ : Circ w} {B : ℕ} (h₁ : AddrLt c₁ B) (h₂ : AddrLt c₂ B) :
    AddrLt (c₁ ++ c₂) B := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg i
  · exact h₂ g hg i
theorem addr_mono {c : Circ w} {B B' : ℕ} (h : AddrLt c B) (hB : B ≤ B') : AddrLt c B' :=
  fun g hg i => lt_of_lt_of_le (h g hg i) hB
end SmallX.CB
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivCircuit (Circuit)
variable {w : ℕ}
def Res8 (c : Circ w) (C Sp : ℕ) : Prop :=
  Circuit.MaxArity c 8 ∧ Circuit.MaxSample c (2 ^ w) ∧ Circuit.cost c ≤ C ∧ c.length ≤ C ∧
    AddrLt c Sp
theorem cost_app (c₁ c₂ : Circ w) : Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost, List.map_append, List.sum_append]
theorem res8_append {c₁ c₂ : Circ w} {C₁ C₂ Sp : ℕ} (h₁ : Res8 c₁ C₁ Sp) (h₂ : Res8 c₂ C₂ Sp) :
    Res8 (c₁ ++ c₂) (C₁ + C₂) Sp := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, ?_, addr_append h₁.2.2.2.2 h₂.2.2.2.2⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact h₁.1 g hg
    · exact h₂.1 g hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact h₁.2.1 g hg
    · exact h₂.2.1 g hg
  · rw [cost_app]; exact Nat.add_le_add h₁.2.2.1 h₂.2.2.1
  · rw [List.length_append]; exact Nat.add_le_add h₁.2.2.2.1 h₂.2.2.2.1
theorem res8_mono {c : Circ w} {C C' Sp Sp' : ℕ} (h : Res8 c C Sp) (hC : C ≤ C') (hS : Sp ≤ Sp') :
    Res8 c C' Sp' :=
  ⟨h.1, h.2.1, le_trans h.2.2.1 hC, le_trans h.2.2.2.1 hC, addr_mono h.2.2.2.2 hS⟩
theorem res8_prune {c : Circ w} {C Sp : ℕ} (h1 : Circuit.MaxArity c 8)
    (h2 : Circuit.MaxSample c (2 ^ w)) (h3 : Circuit.cost c ≤ C) (h4 : AddrLt c Sp) :
    Res8 (PerfORAM.prune c) C Sp :=
  ⟨fun g hg => h1 g (mem_prune hg), fun g hg => h2 g (mem_prune hg), by rw [prune_cost]; exact h3,
    le_trans (prune_length c) h3, fun g hg => h4 g (mem_prune hg)⟩
theorem res8_place (c0 : Circ w) (m B S Q : ℕ) (hd : S + m ≤ Q) (hB : Circuit.cost c0 ≤ B)
    (hK : Circuit.MaxArity c0 8) (hM : Circuit.MaxSample c0 (2 ^ w)) :
    Res8 (PerfORAM.prune (PPlace.placeC c0 m B S Q (Or.inl hd))) (2 * B) (Q + B) := by
  obtain ⟨a1, a2, a3, -, a5⟩ := PPlace.placeC_res c0 m B S Q (Or.inl hd) hB 8 (2 ^ w) hK (by norm_num) hM
    Nat.one_le_two_pow
  exact res8_prune a1 a2 a3 (fun g hg i => by rcases a5 g hg i with h | h <;> omega)
theorem res8_copy (ps : List OptShuffleAux.CP) (Sp : ℕ) (h : ∀ p ∈ ps, p.1.1 < Sp ∧ p.1.2 < Sp) :
    Res8 (OptShuffleAux.copyC ps : Circ w) (2 * ps.length) Sp := by
  refine ⟨fun g hg => le_trans (OptShuffleAux.copyC_arity ps g hg) (by norm_num),
    fun g hg => by rw [OptShuffleAux.copyC_det ps g hg]; exact Nat.one_le_two_pow,
    le_of_eq (OptShuffleAux.copyC_cost ps), by simp [OptShuffleAux.copyC]; omega, ?_⟩
  intro g hg i
  simp only [OptShuffleAux.copyC, List.mem_map] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  fin_cases i
  · exact (h p hp).1
  · exact (h p hp).2
theorem res8_fill (lo len Sp : ℕ) (z : Word w) (h : lo + len ≤ Sp) : Res8 (Circ.fillC lo len z) len Sp := by
  refine ⟨fun g hg => le_trans (Circ.fillC_arity lo len z g hg) (by norm_num),
    fun g hg => by rw [Circ.fillC_det lo len z g hg]; exact Nat.one_le_two_pow,
    le_of_eq (Circ.fillC_cost lo len z), by simp [Circ.fillC], fun g hg i => ?_⟩
  have := Circ.fillC_addr lo len z g hg i; omega
section pass
open OptCompactLib OblivRAMLib.CExt
theorem addr_passC' (gs : List (CG (Word w))) {B : ℕ}
    (h : ∀ g ∈ gs, g.t < B ∧ ∀ a ∈ g.src, a < B) : AddrLt (passC gs) B := by
  intro g hg i
  simp only [passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨c, ⟨q, hq, rfl⟩, hg⟩ := hg
  unfold cellC at hg
  simp only [opC, List.mem_singleton] at hg
  subst hg
  have key : ∀ a ∈ (q.t :: q.src).dedup, a < B := by
    intro a ha
    rcases List.mem_cons.1 (List.mem_dedup.1 ha) with e | e
    · rw [e]; exact (h q hq).1
    · exact (h q hq).2 _ e
  exact key _ (List.get_mem _ i)
end pass
theorem res8_cE1 (L T0 aC Sp : ℕ) (h1 : T0 + 4 * L ≤ Sp) (h2 : aC < Sp) :
    Res8 (EX.cE1 (w := w) L T0 aC) (2 * L) Sp := by
  unfold EX.cE1
  have hc := CkShrink.cost_accC (w := w) aC (fun t => T0 + 4 * t) CkShrink.cntF L
  refine ⟨CkShrink.arity_accC _ _ _ _,
    fun g hg => by rw [CkShrink.det_accC _ _ _ _ g hg]; exact Nat.one_le_two_pow, hc,
    le_trans (CkPos.length_le_cost _ (CkPos.pos_passC _)) hc, ?_⟩
  have := addr_passC' ((List.range L).map (CkShrink.accG (w := w) aC (fun t => T0 + 4 * t)
    CkShrink.cntF)) (B := Sp) (fun g hg => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      simp only [CkShrink.accG, List.mem_singleton, forall_eq]
      have := List.mem_range.1 ht
      exact ⟨h2, by omega⟩)
  exact this
theorem cpE_length (n T0 : ℕ) : (EX.cpE n T0).length ≤ 3 * n := by
  unfold EX.cpE
  exact le_trans (List.length_filterMap_le _ _) (by simp)
theorem res8_cE2 (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w)
    (hnL : n ≤ L) (hT : 3 * n ≤ T0) (hQ : T0 + (4 * L + L) ≤ QW) (hB : 2 ^ 1000 * 4 * L ≤ BW) :
    Res8 (EX.cE2 (w := w) hdist n L T0 QW BW) (BW + L + 2 * BW + 6 * n) (QW + BW) := by
  unfold EX.cE2
  rw [dif_pos hQ]
  obtain ⟨s1, s2, s3, -⟩ := EX.c0D_spec hdist L hL
  have hp := res8_place (EX.c0D hdist w L) (4 * L + L) BW T0 QW hQ (le_trans s3 hB) s2
    (fun g hg => by rw [s1 g hg]; exact Nat.one_le_two_pow)
  have hc := res8_copy (w := w) (EX.cpE n T0) (QW + BW) (by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := (EX.mem_cpE n T0 hT p).1 hp
    rw [hpa]; simp only [EX.srcE]; omega)
  have hcl := cpE_length n T0
  refine res8_mono (res8_append (res8_fill _ _ _ _ le_rfl) (res8_append
    (res8_fill _ _ (QW + BW) _ (by omega)) (res8_append hp hc))) ?_ le_rfl
  omega
end SmallX.CB
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb OptCompactLib
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def enc4 (e : Elem w) : Fin 4 → Word w := fun c =>
  if h : c.val < 3 then encElem e ⟨c.val, h⟩ else Word.zero w
theorem dec_enc4 (hw : 1 ≤ w) (e : Elem w) :
    decElem (fun j : Fin 3 => enc4 e (Fin.castSucc j)) = e := by
  have : (fun j : Fin 3 => enc4 e (Fin.castSucc j)) = encElem e := by
    funext j; simp [enc4, j.isLt]
  rw [this]; exact SmallX.BM.decElem_encElem hw e
def srcOf (n A r : ℕ) : ℕ := if r < n then 3 * r else A + 3 * (r - n)
noncomputable def zG (n A T0 a : ℕ) : OblivRAMLib.CExt.CG (Word w) :=
  ⟨T0 + a, [srcOf n A (a / 4), srcOf n A (a / 4) + 1, srcOf n A (a / 4) + 2],
    fun _ l => enc4 (decElem (fun j : Fin 3 => l.getD j.val (Word.zero w))) ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩⟩
noncomputable def cZ (n m A T0 : ℕ) : Circuit (Word w) :=
  OblivRAMLib.CExt.passC ((List.range (4 * (n + m))).map (zG n A T0))
theorem getD3 (x0 x1 x2 d : Word w) (j : Fin 3) :
    [x0, x1, x2].getD j.val d = ![x0, x1, x2] j := by
  fin_cases j <;> rfl
theorem fin_append_eq {n m : ℕ} {α : Type*} (X : Fin n → α) (Y : Fin m → α) (i : Fin (n + m)) :
    Fin.append X Y i = if h : i.val < n then X ⟨i.val, h⟩ else Y ⟨i.val - n, by omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [Fin.append_left, i.isLt]
  · simp [Fin.append_right]
section cz
variable (n m A T0 : ℕ) (hA : 3 * n ≤ A) (hT : A + 3 * m ≤ T0)
include hA hT in
theorem srcOf_lt (r : ℕ) (hr : r < n + m) : srcOf n A r + 2 < T0 := by
  unfold srcOf; split_ifs <;> omega
include hA hT in
theorem cZ_spec (mem : Mem w) :
    (∀ a, (a < T0 ∨ T0 + 4 * (n + m) ≤ a) → runD (cZ (w := w) n m A T0) mem a = mem a) ∧
    readRecs w 4 (n + m) T0 (runD (cZ (w := w) n m A T0) mem) =
      enc4 ∘ Fin.append (readArr n mem) (readArrAt A m mem) := by
  have hT1 : ((List.range (4 * (n + m))).map (zG (w := w) n A T0)).map OblivRAMLib.CExt.CG.t =
      (List.range (4 * (n + m))).map (fun a => T0 + a) := by
    simp [zG, Function.comp_def]
  have hN : (((List.range (4 * (n + m))).map (zG (w := w) n A T0)).map OblivRAMLib.CExt.CG.t).Nodup := by
    rw [hT1]; exact (List.nodup_range).map (fun a b h => by omega)
  have hS : ∀ g ∈ (List.range (4 * (n + m))).map (zG (w := w) n A T0),
      ∀ h ∈ (List.range (4 * (n + m))).map (zG (w := w) n A T0), g.t ∉ h.src := by
    intro g hg h hh
    simp only [List.mem_map, List.mem_range] at hg hh
    obtain ⟨a, ha, rfl⟩ := hg
    obtain ⟨b, hb, rfl⟩ := hh
    have := srcOf_lt n m A T0 hA hT (b / 4) (by omega)
    simp only [zG, List.mem_cons, List.mem_nil_iff, or_false, not_or]
    omega
  obtain ⟨h1, h2⟩ := OblivRAMLib.CExt.passC_spec _ hN hS mem
  refine ⟨fun a ha => h1 a ?_, ?_⟩
  · rw [hT1]; simp only [List.mem_map, List.mem_range, not_exists, not_and]; intro x hx; omega
  · funext i c
    have hg : zG (w := w) n A T0 (4 * i.val + c.val) ∈ (List.range (4 * (n + m))).map (zG n A T0) :=
      List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩
    have := h2 _ hg
    simp only [zG] at this
    simp only [readRecs, Function.comp_apply]
    unfold cZ
    rw [show T0 + 4 * i.val + c.val = T0 + (4 * i.val + c.val) by omega, this]
    have e1 : (4 * i.val + c.val) / 4 = i.val := by omega
    have e2 : (⟨(4 * i.val + c.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, getD3]
    congr 1
    rw [fin_append_eq]
    unfold srcOf readArr readArrAt
    split_ifs with h
    · congr 1; try (funext j; fin_cases j <;> rfl)
    · congr 1; try (funext j; fin_cases j <;> rfl)
end cz
noncomputable def c0I4 (hdist : OptShuffleAux.DistStmt) (w n m : ℕ) : Circuit (Word w) :=
  if h : n + m < 2 ^ w then
    Classical.choose (OptShuffleAux.intersperse_of_dist hdist w 4 n m (by norm_num) h)
  else []
theorem c0I4_spec (hdist : OptShuffleAux.DistStmt) (n m : ℕ) (h : n + m < 2 ^ w) :
    (c0I4 hdist w n m).MaxArity 8 ∧ (c0I4 hdist w n m).MaxSample (2 ^ w) ∧
      (c0I4 hdist w n m).cost ≤ 2 ^ 1002 * 4 * (n + m) ∧
      ∀ (x y : Fin (n + m) → Rec w 4),
        uprob (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) × (c0I4 hdist w n m).Tape =>
            OptShuffle.output (c0I4 hdist w n m) ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n + m)) => x ∘ π = y) := by
  unfold c0I4; rw [dif_pos h]
  exact Classical.choose_spec (OptShuffleAux.intersperse_of_dist hdist w 4 n m (by norm_num) h)
instance instNeTapeWS (c : Circuit (Word w)) : Nonempty c.Tape := PerfORAM.tapeNe c
noncomputable def Zd (hdist : OptShuffleAux.DistStmt) {n m : ℕ} (t : (c0I4 hdist w n m).Tape)
    (x : Fin (n + m) → Rec w 4) : Fin (n + m) → Elem w :=
  fun q => decElem (fun j : Fin 3 => OptShuffle.output (c0I4 hdist w n m) t x q (Fin.castSucc j))
noncomputable def interK (hdist : OptShuffleAux.DistStmt) (n m : ℕ) (X : Fin n → Elem w)
    (Y : Fin m → Elem w) : PMF (Fin (n + m) → Elem w) :=
  (PMF.uniformOfFintype (c0I4 hdist w n m).Tape).map fun t => Zd hdist t (enc4 ∘ Fin.append X Y)
theorem append_comp_block {n m : ℕ} {α : Type*} (X : Fin n → α) (Y : Fin m → α)
    (σ : Equiv.Perm (Fin n)) (σ₁ : Equiv.Perm (Fin m)) :
    Fin.append (X ∘ ⇑σ) (Y ∘ ⇑σ₁) = Fin.append X Y ∘ ⇑(OptShuffle.blockPerm σ σ₁) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Function.comp_apply, OptShuffleAux.blockPerm_castAdd]; simp
  · rw [Function.comp_apply, OptShuffleAux.blockPerm_natAdd]; simp
theorem intOK (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m : ℕ) (h : n + m < 2 ^ w) :
    IntOK (interK (w := w) hdist n m) := by
  intro A B
  set x : Fin (n + m) → Rec w 4 := enc4 ∘ Fin.append A B with hx
  have e1 : ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ : Equiv.Perm (Fin n) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ₁ : Equiv.Perm (Fin m) =>
        interK hdist n m (A ∘ ⇑σ) (B ∘ ⇑σ₁)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n) × Equiv.Perm (Fin m) × (c0I4 hdist w n m).Tape)).map
        ((fun y q => decElem (fun j : Fin 3 => y q (Fin.castSucc j))) ∘
          fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) × (c0I4 hdist w n m).Tape =>
            OptShuffle.output (c0I4 hdist w n m) ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1)) := by
    rw [OblivRAMLib.uniform_prod, PMF.map_bind]
    congr 1; funext σ
    rw [PMF.map_comp, OblivRAMLib.uniform_prod, PMF.map_bind]
    congr 1; funext σ₁
    rw [PMF.map_comp]
    unfold interK Zd
    congr 1; funext t
    simp only [hx, append_comp_block]
    rfl
  rw [e1, ← PMF.map_comp, SmallX.PPlace.map_of_uprob _ (fun π : Equiv.Perm (Fin (n + m)) => x ∘ ⇑π)
    (fun y => (c0I4_spec hdist n m h).2.2.2 x y), PMF.map_comp]
  congr 1; funext π
  funext q
  simp only [Function.comp_apply, hx]
  exact dec_enc4 hw _
theorem out_perm (hdist : OptShuffleAux.DistStmt) (n m : ℕ) (h : n + m < 2 ^ w)
    (t : (c0I4 hdist w n m).Tape) (x : Fin (n + m) → Rec w 4) :
    ∃ π : Equiv.Perm (Fin (n + m)), OptShuffle.output (c0I4 hdist w n m) t x = x ∘ ⇑π := by
  classical
  have hl := (c0I4_spec hdist n m h).2.2.2 x (OptShuffle.output (c0I4 hdist w n m) t x)
  have hb1 : OptShuffle.blockPerm (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin m)) = 1 := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [OptShuffleAux.blockPerm_castAdd]; rfl
    · rw [OptShuffleAux.blockPerm_natAdd]; rfl
  have hpos : 0 < uprob (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) × (c0I4 hdist w n m).Tape =>
      OptShuffle.output (c0I4 hdist w n m) ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) =
        OptShuffle.output (c0I4 hdist w n m) t x) := by
    unfold uprob
    apply div_pos
    · exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨(1, 1, t), by simp [hb1]⟩)
    · exact_mod_cast Fintype.card_pos
  rw [hl] at hpos
  unfold uprob at hpos
  have h2 := (div_pos_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)).1 hpos
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 (Nat.cast_pos.1 h2)
  have hπ' := (@Finset.mem_filter _ (fun π : Equiv.Perm (Fin (n + m)) =>
    x ∘ ⇑π = OptShuffle.output (c0I4 hdist w n m) t x) (fun _ => Classical.propDecidable _) _ _).1 hπ
  exact ⟨π, hπ'.2.symm⟩
theorem cntR_Zd (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n m : ℕ} (h : n + m < 2 ^ w)
    (t : (c0I4 hdist w n m).Tape) (X : Fin n → Elem w) (Y : Fin m → Elem w) :
    cntR (Zd hdist t (enc4 ∘ Fin.append X Y)) = cntR (Fin.append X Y) := by
  obtain ⟨π, hπ⟩ := out_perm hdist n m h t (enc4 ∘ Fin.append X Y)
  have : Zd hdist t (enc4 ∘ Fin.append X Y) = Fin.append X Y ∘ ⇑π := by
    funext q; unfold Zd; rw [hπ]; exact dec_enc4 hw _
  rw [this, cntR_comp]
theorem distOK (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (L : ℕ) (hL : L < 2 ^ w) :
    DistOK (SmallX.EX.σD hdist w L) := fun μ A hc j =>
  SmallX.EX.σD_marks hdist hw L hL μ A hc j
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb OptCompactLib PerfORAM
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
noncomputable def preC (n m A T0 BW : ℕ) : Circuit (Word w) :=
  cZ n m A T0 ++ (PerfORAM.Circ.fillC 0 T0 (OblivCircuit.Word.zero w) ++
    PerfORAM.Circ.fillC (T0 + 4 * (n + m)) (n + m + 1 + BW) (OblivCircuit.Word.zero w))
noncomputable def restC (hdist : OptShuffleAux.DistStmt) (n m T0 BW : ℕ) : Circuit (Word w) :=
  PerfORAM.prune (SmallX.PPlace.placeC (c0I4 hdist w n m) (4 * (n + m)) BW T0
      (T0 + 5 * (n + m) + 1) (Or.inl (by omega))) ++
    SmallX.EX.cE1 (n + m) T0 (T0 + 5 * (n + m)) ++
    OptShuffleAux.sampC w (T0 + 5 * (n + m)) (T0 + 4 * (n + m)) n 0 (by omega) ++
    SmallX.EX.cE2 hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW
theorem preC_det (n m A T0 BW : ℕ) : (preC (w := w) n m A T0 BW).Deterministic :=
  SmallX.EX.det_app (OblivRAMLib.CExt.det_passC _)
    (SmallX.EX.det_app (PerfORAM.Circ.fillC_det _ _ _) (PerfORAM.Circ.fillC_det _ _ _))
theorem preC_val (n m A T0 BW : ℕ) (mem : ℕ → Word w) (a : ℕ) :
    runD (preC (w := w) n m A T0 BW) mem a =
      if T0 + 4 * (n + m) ≤ a ∧ a < T0 + 4 * (n + m) + (n + m + 1 + BW) then OblivCircuit.Word.zero w
      else if 0 ≤ a ∧ a < 0 + T0 then OblivCircuit.Word.zero w else runD (cZ n m A T0) mem a := by
  unfold preC
  rw [runD_append, runD_append, SmallX.EX.runD_fill, SmallX.EX.runD_fill]
theorem uprod_map {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α × β → γ) : (PMF.uniformOfFintype (α × β)).map f =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map fun b => f (a, b) := by
  rw [OblivRAMLib.uniform_prod, PMF.map_bind]
  congr 1; funext a; rw [PMF.map_comp]; rfl
theorem samp_law (C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C) (c : ℕ),
    (PMF.uniformOfFintype (OptShuffleAux.sampC w C base k j h).Tape).map
      (fun ts => List.ofFn (OptShuffleAux.samp w C base k j h ts c)) = seqSub k c
  | 0, j, h, c => by
    have : (fun ts : (OptShuffleAux.sampC w C base 0 j h).Tape =>
        List.ofFn (OptShuffleAux.samp w C base 0 j h ts c)) = Function.const _ [] := by
      funext ts; simp
    rw [this, PMF.map_const]; rfl
  | k + 1, j, h, c => by
    refine (uprod_map (α := Fin (k + 1))
      (β := (OptShuffleAux.sampC w C base k (j + 1) (by omega)).Tape)
      (fun ts => List.ofFn (OptShuffleAux.samp w C base (k + 1) j h ts c))).trans ?_
    rw [seqSub]
    congr 1; funext x
    rw [← samp_law C base k (j + 1) (by omega) (if x.val < c then c - 1 else c), PMF.map_comp]
    congr 1; funext ts
    simp only [Function.comp_apply, OptShuffleAux.samp, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
theorem count_ofFn : ∀ {k : ℕ} (B : Fin k → Bool), (List.ofFn B).count true = OptShuffleAux.cnt B
  | 0, B => by simp [OptShuffleAux.cnt]
  | k + 1, B => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn, OptShuffleAux.cnt_tail]
    change _ = _ + OptShuffleAux.cnt (fun i => B i.succ)
    cases h : B 0 <;> simp <;> omega
theorem getD_ofFn {k : ℕ} (B : Fin k → Bool) (q : ℕ) (hq : q < k) :
    (List.ofFn B).getD q false = B ⟨q, hq⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [hq]
theorem bitw_eq (b : Bool) : OptShuffleAux.bitw w b = OblivRAMLib2.CkxM.bitW b := by
  cases b
  · exact Fin.ext (by simp [OptShuffleAux.bitw, OblivRAMLib2.CkxM.bitW, OblivRAMLib.CExt.wN,
      Word.ofNat, OblivCircuit.Word.zero])
  · rfl
theorem markF_eq (y : Rec w 4) :
    SmallX.EX.markF (y 0) = (decElem (fun j : Fin 3 => y (Fin.castSucc j))).isSome := by
  unfold SmallX.EX.markF decElem
  simp only [Fin.castSucc_zero]
  by_cases h : y 0 = Word.ofNat w 1
  · rw [if_pos h]; simp [h, OblivRAMLib.CExt.wN]
  · rw [if_neg h]; simp [OblivRAMLib.CExt.wN, h]
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb OptCompactLib PerfORAM
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem sampC_addr (C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C),
    ∀ g ∈ OptShuffleAux.sampC w C base k j h, ∀ i, g.addr i < C + 1
  | 0, _, _ => fun g hg => by simp [OptShuffleAux.sampC] at hg
  | k + 1, j, h => by
    intro g hg i
    simp only [OptShuffleAux.sampC, List.mem_cons] at hg
    rcases hg with rfl | hg
    · fin_cases i <;> simp [OptShuffleAux.sampGate] <;> omega
    · exact sampC_addr C base k (j + 1) (by omega) g hg i
theorem sampC_length (C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C),
    (OptShuffleAux.sampC w C base k j h).length = k
  | 0, _, _ => rfl
  | k + 1, j, h => by
    simp only [OptShuffleAux.sampC, List.length_cons]
    rw [sampC_length C base k (j + 1)]
theorem res8_samp (C base k j : ℕ) (h : base + j + k ≤ C) (Sp : ℕ) (hC : C < Sp) (hk : k ≤ 2 ^ w) :
    SmallX.CB.Res8 (OptShuffleAux.sampC w C base k j h) (2 * k) Sp := by
  refine ⟨fun g hg => le_trans (OptShuffleAux.sampC_arity w C base k j h g hg) (by norm_num),
    fun g hg => le_trans (OptShuffleAux.sampC_sample w C base k j h g hg) hk,
    le_of_eq (OptShuffleAux.sampC_cost w C base k j h), ?_, ?_⟩
  · rw [sampC_length]; omega
  · intro g hg i
    have := sampC_addr C base k j h g hg i
    omega
theorem res8_cZ (n m A T0 : ℕ) (hA : 3 * n ≤ A) (hT : A + 3 * m ≤ T0) (Sp : ℕ)
    (hS : T0 + 4 * (n + m) ≤ Sp) :
    SmallX.CB.Res8 (cZ (w := w) n m A T0) (16 * (n + m)) Sp := by
  have hsrc : ∀ g ∈ (List.range (4 * (n + m))).map (zG (w := w) n A T0), g.src.length + 1 ≤ 4 := by
    intro g hg
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
    simp [zG]
  have hcost : Circuit.cost (cZ (w := w) n m A T0) ≤ 16 * (n + m) := by
    have := OblivRAMLib.CExt.cost_passC _ hsrc
    simp only [List.length_map, List.length_range] at this
    unfold cZ; omega
  refine ⟨OblivRAMLib.CExt.arity_passC _ (fun g hg => le_trans (hsrc g hg) (by norm_num)),
    fun g hg => by rw [OblivRAMLib.CExt.det_passC _ g hg]; exact Nat.one_le_two_pow, hcost,
    le_trans (OblivRAMLib.CkPos.length_le_cost _ (OblivRAMLib.CkPos.pos_passC _)) hcost, ?_⟩
  apply SmallX.CB.addr_passC'
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
  have ha' := List.mem_range.1 ha
  have hs := srcOf_lt n m A T0 hA hT (a / 4) (by omega)
  refine ⟨by simp only [zG]; omega, ?_⟩
  intro b hb
  simp only [zG, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> omega
def mcost (n m T0 BW : ℕ) : ℕ := 20 * (n + m) + T0 + 1 + 6 * BW + 8 * n
section res
variable (hdist : OptShuffleAux.DistStmt) (n m A T0 BW : ℕ)
  (hA : 3 * n ≤ A) (hT : A + 3 * m ≤ T0) (hL : n + m < 2 ^ w)
  (hB1 : (c0I4 hdist w n m).cost ≤ BW) (hB2 : 2 ^ 1000 * 4 * (n + m) ≤ BW)
include hA hT hL hB1 hB2 in
theorem res8_restC :
    SmallX.CB.Res8 (restC (w := w) hdist n m T0 BW)
      (2 * BW + 2 * (n + m) + 2 * n + (BW + (n + m) + 2 * BW + 6 * n)) (T0 + 5 * (n + m) + 1 + BW) := by
  obtain ⟨s1, s2, -, -⟩ := c0I4_spec (w := w) hdist n m hL
  unfold restC
  refine SmallX.CB.res8_append (SmallX.CB.res8_append (SmallX.CB.res8_append
    (SmallX.CB.res8_place _ _ _ _ _ (by omega) hB1 s1 s2)
    (SmallX.CB.res8_cE1 _ _ _ _ (by omega) (by omega)))
    (res8_samp _ _ _ _ _ _ (by omega) (by omega)))
    (SmallX.CB.res8_cE2 hdist n (n + m) T0 _ BW hL (by omega) (by omega) (by omega) hB2)
end res
section agree
variable (hdist : OptShuffleAux.DistStmt) (n m A T0 BW : ℕ)
  (hA : 3 * n ≤ A) (hT : A + 3 * m ≤ T0) (hL : n + m < 2 ^ w)
  (hB1 : (c0I4 hdist w n m).cost ≤ BW) (hB2 : 2 ^ 1000 * 4 * (n + m) ≤ BW)
include hA hT in
theorem preC_agree (mem1 mem2 : Mem w) (h1 : readArr n mem1 = readArr n mem2)
    (h2 : readArrAt A m mem1 = readArrAt A m mem2) (a : ℕ) (ha : a < T0 + 5 * (n + m) + 1 + BW) :
    runD (preC (w := w) n m A T0 BW) mem1 a = runD (preC (w := w) n m A T0 BW) mem2 a := by
  rw [preC_val, preC_val]
  split_ifs with e1 e2
  · rfl
  · rfl
  · have r1 := (cZ_spec n m A T0 hA hT mem1).2
    have r2 := (cZ_spec n m A T0 hA hT mem2).2
    rw [h1, h2, ← r2] at r1
    have hq : (a - T0) / 4 < n + m := by omega
    have e := congrFun (congrFun r1 ⟨(a - T0) / 4, hq⟩) ⟨(a - T0) % 4, Nat.mod_lt _ (by norm_num)⟩
    simp only [readRecs] at e
    have ea : T0 + 4 * ((a - T0) / 4) + (a - T0) % 4 = a := by omega
    rw [ea] at e
    exact e
end agree
section kernel
variable (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m A T0 BW : ℕ) (hn : 1 ≤ n)
  (hA : 3 * n ≤ A) (hT : A + 3 * m ≤ T0) (hL : n + m < 2 ^ w)
  (hB1 : (c0I4 hdist w n m).cost ≤ BW) (hB2 : 2 ^ 1000 * 4 * (n + m) ≤ BW)
theorem map_pair {α β : Type} (p : PMF α) (f : α → β) (tM : Trace) :
    p.map (fun M => (f M, tM)) = (p.map f).map fun X => (X, tM) := by
  rw [PMF.map_comp]; rfl
end kernel
theorem cntR_append {n m : ℕ} (A : Fin n → Elem w) (B : Fin m → Elem w) :
    cntR (Fin.append A B) = cntR A + cntR B := by
  classical
  unfold cntR realSet
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
theorem cnt_of_same {n m : ℕ} (C A : Fin n → Elem w) (B : Fin m → Elem w) (hSR : SameReals C A B) :
    cntR (Fin.append A B) ≤ n := by
  classical
  have hcnt : ∀ e, (Finset.univ.filter fun j => C j = some e).card =
      (Finset.univ.filter fun i => Fin.append A B i = some e).card := fun e => by
    rw [hSR e, append_count]
  unfold cntR realSet
  rw [card_isSome_eq_sum (Fin.append A B), ← Finset.sum_congr rfl fun e _ => hcnt e,
    ← card_isSome_eq_sum C]
  simpa using Finset.card_le_univ (Finset.univ.filter fun j => (C j).isSome = true)
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.SecXComb OptCompactLib PerfORAM
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
section rest
variable (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m T0 BW : ℕ) (hn : 1 ≤ n)
  (hL : n + m < 2 ^ w) (hT0 : 3 * n ≤ T0)
  (hB1 : (c0I4 hdist w n m).cost ≤ BW) (hB2 : 2 ^ 1000 * 4 * (n + m) ≤ BW)
include hw hn hL hT0 hB1 hB2 in
theorem rest_good (m1 : Mem w) (X : Fin n → Elem w) (Y : Fin m → Elem w)
    (hz1 : ∀ a, (T0 + 5 * (n + m) + 1) ≤ a → a < (T0 + 5 * (n + m) + 1) + BW → m1 a = Word.zero w)
    (hZr : readRecs w 4 (n + m) T0 m1 = enc4 ∘ Fin.append X Y)
    (hc : cntR (Fin.append X Y) ≤ n) :
    (RunD (restC hdist n m T0 BW) m1).map (readArr n) =
      (interK hdist n m X Y).bind fun Z =>
        (seqSub n (cntR Z)).map fun bits => spreadOut n m (SmallX.EX.σD hdist w (n + m)) Z bits := by
  set c0 := c0I4 hdist w n m
  set x : Fin (n + m) → Rec w 4 := enc4 ∘ Fin.append X Y with hx
  have hP : RunD (PerfORAM.prune (SmallX.PPlace.placeC c0 (4 * (n + m)) BW T0 (T0 + 5 * (n + m) + 1) (Or.inl (by omega)))) m1 =
      (PMF.uniformOfFintype c0.Tape).map (fun t => writeRecs m1 T0 (OptShuffle.output c0 t x)) := by
    rw [RunD_prune, SmallX.PPlace.placeC_law c0 4 (n + m) BW T0 (T0 + 5 * (n + m) + 1) (by norm_num) hB1 _ m1 hz1, hZr]
  have hE1 : ∀ M, RunD (SmallX.EX.cE1 (w := w) (n + m) T0 (T0 + 5 * (n + m))) M = PMF.pure (runD (SmallX.EX.cE1 (n + m) T0 (T0 + 5 * (n + m))) M) :=
    fun M => RunD_det _ _ _ (fun t => run_eq_runD _ (OblivRAMLib2.CkShrink.det_accC _ _ _ _) t M)
  have hE2 : ∀ M, RunD (SmallX.EX.cE2 (w := w) hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW) M =
      PMF.pure (runD (SmallX.EX.cE2 hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW) M) :=
    fun M => RunD_det _ _ _ (fun t => run_eq_runD _ (SmallX.EX.cE2_det hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW hL) t M)
  unfold restC
  rw [RunD_append, RunD_append, RunD_append, hP]
  simp only [hE1, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, Function.comp_def]
  unfold interK
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext t
  simp only [Function.comp_apply]
  set Z := Zd hdist t x with hZdef
  set M2 := writeRecs m1 T0 (OptShuffle.output c0 t x) with hM2
  set M3 := runD (SmallX.EX.cE1 (w := w) (n + m) T0 (T0 + 5 * (n + m))) M2 with hM3
  have hrec : ∀ (q : Fin (n + m)) (j : Fin 4), M2 (T0 + 4 * q.val + j.val) = OptShuffle.output c0 t x q j :=
    fun q j => writeRecs_apply_in _ _ _ q j
  have hcz : cntR Z = cntR (Fin.append X Y) := cntR_Zd hdist hw hL t X Y
  have hcn : cntR Z ≤ n := by rw [hcz]; exact hc
  obtain ⟨hc1, hc2⟩ := SmallX.EX.cE1_spec (w := w) (n + m) T0 (T0 + 5 * (n + m)) hL (by omega) (fun t _ => by omega) M2
  have hcnt : (Finset.univ.filter fun q : Fin (n + m) => M2 (T0 + 4 * q.val) = OblivRAMLib.CExt.wN w 1).card =
      cntR Z := by
    unfold cntR realSet
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e := hrec q 0
    simp only [Fin.val_zero, Nat.add_zero] at e
    rw [e, hZdef, Zd, ← markF_eq]
    simp [SmallX.EX.markF]
    exact Iff.rfl
  have hM3a : M3 (T0 + 5 * (n + m)) = OptShuffleAux.wnat w (cntR Z) := by
    apply Fin.ext
    rw [hc1, hcnt, OptShuffleAux.wnat_val (by omega)]
  have hM3r : ∀ (q : Fin (n + m)) (j : Fin 4), M3 (T0 + 4 * q.val + j.val) = OptShuffle.output c0 t x q j := by
    intro q j; rw [hM3, hc2 _ (by have := q.2; have := j.2; omega), hrec]
  unfold RunD at hE2 ⊢
  simp only [hE2]
  rw [show ∀ (p : PMF (ℕ → Word w)), (p.bind fun mem => PMF.pure (runD (SmallX.EX.cE2 (w := w) hdist n
      (n + m) T0 (T0 + 5 * (n + m) + 1) BW) mem)) =
      p.map (runD (SmallX.EX.cE2 hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW)) from fun p => rfl,
    PMF.map_comp, PMF.map_comp]
  rw [← samp_law (w := w) (T0 + 5 * (n + m)) (T0 + 4 * (n + m)) n 0 (by omega) (cntR Z), PMF.map_comp]
  congr 1; funext ts
  simp only [Function.comp_apply]
  set bits := List.ofFn (OptShuffleAux.samp w (T0 + 5 * (n + m)) (T0 + 4 * (n + m)) n 0 (by omega) ts (cntR Z)) with hbits
  set M4 := Circuit.run (OptShuffleAux.sampC w (T0 + 5 * (n + m)) (T0 + 4 * (n + m)) n 0 (by omega)) ts M3 with hM4
  have hM4r : ∀ (q : Fin (n + m)) (j : ℕ) (hj : j < 3), M4 (T0 + 4 * q.val + j) =
      OptShuffle.output c0 t x q ⟨j, by omega⟩ := by
    intro q j hj
    rw [hM4, OptShuffleAux.run_sampC_frame _ _ _ _ _ _ _ _ _ (by have := q.2; omega)
      (Or.inl (by have := q.2; omega))]
    exact hM3r q ⟨j, by omega⟩
  have hlen : bits.length = n := by simp [hbits]
  have hb : ∀ q, q < n → M4 (T0 + 4 * (n + m) + q) = OblivRAMLib2.CkxM.bitW (bits.getD q false) := by
    intro q hq
    have := OptShuffleAux.run_sampC_bits w (T0 + 5 * (n + m)) (T0 + 4 * (n + m)) n 0 (by omega) ts M3 (cntR Z) (by omega) hM3a ⟨q, hq⟩
    simp only [Nat.add_zero] at this
    rw [hM4, this, hbits, getD_ofFn _ q hq, bitw_eq]
  have hcount : (Finset.univ.filter fun q : Fin (n + m) => M4 (T0 + 4 * q.val) = OblivRAMLib.CExt.wN w 1).card =
      bits.count true := by
    rw [hbits, count_ofFn, OptShuffleAux.cnt_samp _ _ _ _ _ _ _ _ hcn, ← hcnt]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e1 := hM4r q 0 (by norm_num)
    have e2 := hrec q 0
    simp only [Nat.add_zero, Fin.val_zero] at e1 e2
    rw [e1, e2]; rfl
  funext p
  unfold readArr
  have hval : ∀ j : Fin 3, runD (SmallX.EX.cE2 (w := w) hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW) M4 (3 * p.val + j.val) =
      M4 (T0 + 4 * (SmallX.EX.σD hdist w (n + m) (fun q => SmallX.EX.markF (M4 (T0 + 4 * q.val)))
        (SmallX.EX.Ab (n + m) bits) (Fin.castLE (by omega) p)).val + j.val) :=
    fun j => SmallX.EX.cE2_out hdist n (n + m) T0 (T0 + 5 * (n + m) + 1) BW hL (by omega) (by omega) (by omega) hB2 M4 bits hlen
      hb hcount p j.val j.isLt
  simp only [hval]
  have hmk : (fun q : Fin (n + m) => SmallX.EX.markF (M4 (T0 + 4 * q.val))) = marksZ Z := by
    funext q
    have e1 := hM4r q 0 (by norm_num)
    simp only [Nat.add_zero] at e1
    rw [e1, marksZ, hZdef, Zd, ← markF_eq]
    rfl
  have hAb : SmallX.EX.Ab (n + m) bits = extB n m bits := by
    funext q
    unfold SmallX.EX.Ab extB
    split_ifs with h
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [hmk, hAb]
  unfold spreadOut
  have hcast : (Fin.castLE (by omega) p : Fin (n + m)) = Fin.castAdd m p := Fin.ext rfl
  rw [hcast]
  rw [hZdef, Zd]
  congr 1; funext j
  rw [hM4r _ j.val j.isLt]
  rfl
end rest
noncomputable def stI (hdist : OptShuffleAux.DistStmt) (n m1 m2 T0 BW : ℕ) : Circuit (Word w) :=
  PerfORAM.prune (SmallX.PPlace.placeC (c0I4 hdist w m1 m2) (4 * (m1 + m2)) BW (T0 + 4 * n)
    (T0 + 5 * (n + (m1 + m2)) + 1) (Or.inl (by omega)))
noncomputable def mergeC2 (hdist : OptShuffleAux.DistStmt) (n m1 m2 A T0 BW : ℕ) : Circuit (Word w) :=
  preC n (m1 + m2) A T0 BW ++ (stI hdist n m1 m2 T0 BW ++ restC hdist n (m1 + m2) T0 BW)
theorem append_split {m1 m2 : ℕ} {α : Type*} (Y : Fin (m1 + m2) → α) :
    Fin.append (Y ∘ Fin.castAdd m2) (Y ∘ Fin.natAdd m1) = Y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl
theorem append_castAdd {m1 m2 : ℕ} {α : Type*} (U : Fin m1 → α) (V : Fin m2 → α) :
    Fin.append U V ∘ Fin.castAdd m2 = U := by
  funext i; simp [Fin.append_left]
theorem append_natAdd {m1 m2 : ℕ} {α : Type*} (U : Fin m1 → α) (V : Fin m2 → α) :
    Fin.append U V ∘ Fin.natAdd m1 = V := by
  funext i; simp [Fin.append_right]
theorem out_enc (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n m : ℕ} (h : n + m < 2 ^ w)
    (t : (c0I4 hdist w n m).Tape) (V : Fin (n + m) → Elem w) :
    OptShuffle.output (c0I4 hdist w n m) t (enc4 ∘ V) = enc4 ∘ Zd hdist t (enc4 ∘ V) := by
  obtain ⟨π, hπ⟩ := out_perm hdist n m h t (enc4 ∘ V)
  funext q
  have : Zd hdist t (enc4 ∘ V) q = V (π q) := by
    unfold Zd; rw [hπ]; exact dec_enc4 hw _
  rw [Function.comp_apply, this, hπ]; rfl
theorem cntR_Zd' (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n m : ℕ} (h : n + m < 2 ^ w)
    (t : (c0I4 hdist w n m).Tape) (V : Fin (n + m) → Elem w) :
    cntR (Zd hdist t (enc4 ∘ V)) = cntR V := by
  obtain ⟨π, hπ⟩ := out_perm hdist n m h t (enc4 ∘ V)
  have : Zd hdist t (enc4 ∘ V) = V ∘ ⇑π := by
    funext q; unfold Zd; rw [hπ]; exact dec_enc4 hw _
  rw [this, cntR_comp]
noncomputable def MgOf2 (hdist : OptShuffleAux.DistStmt) (n m1 m2 : ℕ) (tM : Trace)
    (X : Fin n → Elem w) (Y : Fin (m1 + m2) → Elem w) : PMF ((Fin n → Elem w) × Trace) :=
  (interK hdist m1 m2 (Y ∘ Fin.castAdd m2) (Y ∘ Fin.natAdd m1)).bind
    (MgOf (interK hdist n (m1 + m2)) (SmallX.EX.σD hdist w (n + (m1 + m2))) tM X)
section law2
variable (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m1 m2 A T0 BW : ℕ) (hn : 1 ≤ n)
  (hA : 3 * n ≤ A) (hT : A + 3 * (m1 + m2) ≤ T0) (hL : n + (m1 + m2) < 2 ^ w)
  (hB1 : (c0I4 hdist w n (m1 + m2)).cost ≤ BW) (hB1' : (c0I4 hdist w m1 m2).cost ≤ BW)
  (hB2 : 2 ^ 1000 * 4 * (n + (m1 + m2)) ≤ BW)
include hw hn hA hT hL hB1 hB1' hB2 in
theorem merge2_good (tM : Trace) (mem0 : Mem w)
    (hc : cntR (Fin.append (readArr n mem0) (readArrAt A (m1 + m2) mem0)) ≤ n) :
    (RunD (mergeC2 hdist n m1 m2 A T0 BW) mem0).map (fun M => (readArr n M, tM)) =
      MgOf2 hdist n m1 m2 tM (readArr n mem0) (readArrAt A (m1 + m2) mem0) := by
  set X := readArr n mem0
  set Y := readArrAt A (m1 + m2) mem0
  have hL' : m1 + m2 < 2 ^ w := by omega
  obtain ⟨-, hZr0⟩ := cZ_spec n (m1 + m2) A T0 hA hT mem0
  set M1 := runD (preC (w := w) n (m1 + m2) A T0 BW) mem0 with hM1
  have hZ : RunD (preC (w := w) n (m1 + m2) A T0 BW) mem0 = PMF.pure M1 :=
    RunD_det _ _ _ (fun t => run_eq_runD _ (preC_det n (m1 + m2) A T0 BW) t mem0)
  have hz1 : ∀ a, (T0 + 5 * (n + (m1 + m2)) + 1) ≤ a → a < (T0 + 5 * (n + (m1 + m2)) + 1) + BW →
      M1 a = Word.zero w :=
    fun a h1 h2 => by rw [hM1, preC_val, if_pos ⟨by omega, by omega⟩]; rfl
  have hZr : readRecs w 4 (n + (m1 + m2)) T0 M1 = enc4 ∘ Fin.append X Y := by
    rw [← hZr0]
    funext q j
    simp only [readRecs]
    rw [hM1, preC_val, if_neg (by have := q.2; have := j.2; omega), if_neg (by omega)]
  have hY : readRecs w 4 (m1 + m2) (T0 + 4 * n) M1 = enc4 ∘ Y := by
    rw [readRecs_right (n₁ := n) M1 T0, hZr]
    funext i
    simp only [Function.comp_apply, Fin.append_right]
  set c1 := c0I4 hdist w m1 m2 with hc1
  have hS : RunD (stI (w := w) hdist n m1 m2 T0 BW) M1 =
      (PMF.uniformOfFintype c1.Tape).map (fun t => writeRecs M1 (T0 + 4 * n)
        (OptShuffle.output c1 t (enc4 ∘ Y))) := by
    unfold stI
    rw [RunD_prune, SmallX.PPlace.placeC_law c1 4 (m1 + m2) BW (T0 + 4 * n) _ (by norm_num) hB1' _ M1 hz1, hY]
  have eY : enc4 ∘ Y = enc4 ∘ Fin.append (Y ∘ Fin.castAdd m2) (Y ∘ Fin.natAdd m1) := by
    rw [append_split]
  unfold mergeC2
  rw [RunD_append, hZ, PMF.pure_bind, RunD_append, hS, PMF.bind_map]
  unfold MgOf2 interK
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext t
  simp only [Function.comp_apply]
  rw [← eY]
  set Y' := Zd hdist t (enc4 ∘ Y) with hY'
  set M2 := writeRecs M1 (T0 + 4 * n) (OptShuffle.output c1 t (enc4 ∘ Y)) with hM2
  have hout : OptShuffle.output c1 t (enc4 ∘ Y) = enc4 ∘ Y' := out_enc hdist hw hL' t Y
  have hz2 : ∀ a, (T0 + 5 * (n + (m1 + m2)) + 1) ≤ a → a < (T0 + 5 * (n + (m1 + m2)) + 1) + BW →
      M2 a = Word.zero w := by
    intro a h1 h2
    rw [hM2, writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
    exact hz1 a h1 h2
  have hZr2 : readRecs w 4 (n + (m1 + m2)) T0 M2 = enc4 ∘ Fin.append X Y' := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) q
    · have e1 : readRecs w 4 (n + (m1 + m2)) T0 M2 (Fin.castAdd (m1 + m2) i) =
          readRecs w 4 (n + (m1 + m2)) T0 M1 (Fin.castAdd (m1 + m2) i) := by
        funext j
        simp only [readRecs, hM2]
        rw [writeRecs_apply_out _ _ _ _ (Or.inl (by simp; have := i.2; have := j.2; omega))]
      rw [e1, hZr]
      simp only [Function.comp_apply, Fin.append_left]
    · have e1 : readRecs w 4 (n + (m1 + m2)) T0 M2 (Fin.natAdd n i) =
          readRecs w 4 (m1 + m2) (T0 + 4 * n) M2 i := by
        rw [readRecs_right (n₁ := n) M2 T0]
      rw [e1, hM2, readRecs_writeRecs, hout]
      simp only [Function.comp_apply, Fin.append_right]
  have hc2 : cntR (Fin.append X Y') ≤ n := by
    rw [cntR_append, hY', cntR_Zd' hdist hw hL' t Y, ← cntR_append]; exact hc
  have hR := rest_good hdist hw n (m1 + m2) T0 BW hn hL (by omega) hB1 hB2 M2 X Y' hz2 hZr2 hc2
  rw [show (fun M : Mem w => (readArr n M, tM)) = (fun x => (x, tM)) ∘ readArr n from rfl,
    ← PMF.map_comp, hR]
  unfold MgOf interK
  rw [PMF.map_bind]
  congr 1; funext Z
  rw [PMF.map_comp]
  rfl
end law2
section res2
variable (hdist : OptShuffleAux.DistStmt) (n m1 m2 A T0 BW : ℕ)
  (hA : 3 * n ≤ A) (hT : A + 3 * (m1 + m2) ≤ T0) (hL : n + (m1 + m2) < 2 ^ w)
  (hB1 : (c0I4 hdist w n (m1 + m2)).cost ≤ BW) (hB1' : (c0I4 hdist w m1 m2).cost ≤ BW)
  (hB2 : 2 ^ 1000 * 4 * (n + (m1 + m2)) ≤ BW)
include hA hT hL hB1 hB1' hB2 in
theorem res8_tail2 :
    SmallX.CB.Res8 (stI (w := w) hdist n m1 m2 T0 BW ++ restC hdist n (m1 + m2) T0 BW)
      (2 * BW + (2 * BW + 2 * (n + (m1 + m2)) + 2 * n + (BW + (n + (m1 + m2)) + 2 * BW + 6 * n)))
      (T0 + 5 * (n + (m1 + m2)) + 1 + BW) := by
  have hL' : m1 + m2 < 2 ^ w := by omega
  obtain ⟨s1, s2, -, -⟩ := c0I4_spec (w := w) hdist m1 m2 hL'
  unfold stI
  exact SmallX.CB.res8_append (SmallX.CB.res8_place _ _ _ _ _ (by omega) hB1' s1 s2)
    (res8_restC hdist n (m1 + m2) A T0 BW hA hT hL hB1 hB2)
include hA hT hL hB1 hB1' hB2 in
theorem res8_merge2 :
    SmallX.CB.Res8 (mergeC2 (w := w) hdist n m1 m2 A T0 BW) (mcost n (m1 + m2) T0 BW + 2 * BW)
      (T0 + 5 * (n + (m1 + m2)) + 1 + BW) := by
  unfold mergeC2 preC mcost
  refine SmallX.CB.res8_mono (SmallX.CB.res8_append (SmallX.CB.res8_append
    (res8_cZ n (m1 + m2) A T0 hA hT _ (by omega))
    (SmallX.CB.res8_append (SmallX.CB.res8_fill _ _ _ _ (by omega))
      (SmallX.CB.res8_fill _ _ _ _ (by omega))))
    (res8_tail2 hdist n m1 m2 A T0 BW hA hT hL hB1 hB1' hB2)) ?_ le_rfl
  omega
include hA hT hL hB1 hB1' hB2 in
theorem merge2_agree (mem1 mem2 : Mem w) (h1 : readArr n mem1 = readArr n mem2)
    (h2 : readArrAt A (m1 + m2) mem1 = readArrAt A (m1 + m2) mem2) :
    (RunD (mergeC2 hdist n m1 m2 A T0 BW) mem1).map (readArr n) =
      (RunD (mergeC2 hdist n m1 m2 A T0 BW) mem2).map (readArr n) := by
  have hR := (res8_tail2 (w := w) hdist n m1 m2 A T0 BW hA hT hL hB1 hB1' hB2).2.2.2.2
  have hd : ∀ M : ℕ → Word w, RunD (preC (w := w) n (m1 + m2) A T0 BW) M =
      PMF.pure (runD (preC (w := w) n (m1 + m2) A T0 BW) M) :=
    fun M => RunD_det _ _ _ (fun t => run_eq_runD _ (preC_det n (m1 + m2) A T0 BW) t M)
  unfold mergeC2
  rw [RunD_append, RunD_append, hd, hd, PMF.pure_bind, PMF.pure_bind]
  unfold RunD
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext t
  simp only [Function.comp_apply]
  unfold readArr
  funext i
  congr 1
  funext c
  apply PerfORAM.Circ.run_local {a | a < T0 + 5 * (n + (m1 + m2)) + 1 + BW} _ (fun g hg j => hR g hg j)
  · intro a ha
    exact preC_agree n (m1 + m2) A T0 BW hA hT mem1 mem2 h1 h2 a ha
  · show 3 * i.val + c.val < _
    have := i.2; have := c.2; omega
end res2
open Classical in
noncomputable def Mgw2 (hdist : OptShuffleAux.DistStmt) (n m1 m2 A T0 BW : ℕ) (tM : Trace)
    (X : Fin n → Elem w) (Y : Fin (m1 + m2) → Elem w) : PMF ((Fin n → Elem w) × Trace) :=
  if h : ∃ mem : Mem w, readArr n mem = X ∧ readArrAt A (m1 + m2) mem = Y then
    (RunD (mergeC2 hdist n m1 m2 A T0 BW) (Classical.choose h)).map fun M => (readArr n M, tM)
  else MgOf2 hdist n m1 m2 tM X Y
section kernel2
variable (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m1 m2 A T0 BW : ℕ) (hn : 1 ≤ n)
  (hA : 3 * n ≤ A) (hT : A + 3 * (m1 + m2) ≤ T0) (hL : n + (m1 + m2) < 2 ^ w)
  (hB1 : (c0I4 hdist w n (m1 + m2)).cost ≤ BW) (hB1' : (c0I4 hdist w m1 m2).cost ≤ BW)
  (hB2 : 2 ^ 1000 * 4 * (n + (m1 + m2)) ≤ BW)
include hA hT hL hB1 hB1' hB2 in
theorem Mgw2_eq (tM : Trace) (mem : Mem w) :
    Mgw2 hdist n m1 m2 A T0 BW tM (readArr n mem) (readArrAt A (m1 + m2) mem) =
      (RunD (mergeC2 hdist n m1 m2 A T0 BW) mem).map fun M => (readArr n M, tM) := by
  have h : ∃ mem' : Mem w, readArr n mem' = readArr n mem ∧
      readArrAt A (m1 + m2) mem' = readArrAt A (m1 + m2) mem := ⟨mem, rfl, rfl⟩
  unfold Mgw2
  rw [dif_pos h, map_pair, map_pair,
    merge2_agree hdist n m1 m2 A T0 BW hA hT hL hB1 hB1' hB2 _ _ (Classical.choose_spec h).1
      (Classical.choose_spec h).2]
  rw [show (fun X : Fin n → Elem w => X) = id from rfl, PMF.map_id, ← map_pair]
include hw hn hA hT hL hB1 hB1' hB2 in
theorem Mgw2_good (tM : Trace) (X : Fin n → Elem w) (Y : Fin (m1 + m2) → Elem w)
    (hc : cntR (Fin.append X Y) ≤ n) :
    Mgw2 hdist n m1 m2 A T0 BW tM X Y = MgOf2 hdist n m1 m2 tM X Y := by
  unfold Mgw2
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Classical.choose_spec h
    have hc' : cntR (Fin.append (readArr n (Classical.choose h))
        (readArrAt A (m1 + m2) (Classical.choose h))) ≤ n := by
      rw [h1, h2]; exact hc
    rw [merge2_good hdist hw n m1 m2 A T0 BW hn hA hT hL hB1 hB1' hB2 _ _ hc', h1, h2]
  · rfl
end kernel2
theorem mergeOK2_of (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m1 m2 : ℕ)
    (hL : n + (m1 + m2) < 2 ^ w) (tM : Trace) :
    MergeOK2 (MgOf2 (w := w) hdist n m1 m2 tM) (PMF.pure tM) := by
  intro A C B₁ B₂ hSR
  rw [← mergeOK_of _ _ (intOK hdist hw n (m1 + m2) hL) (distOK hdist hw (n + (m1 + m2)) hL) tM A C
    (Fin.append B₁ B₂) hSR]
  have hI := intOK hdist hw m1 m2 (by omega) B₁ B₂
  set Mg := MgOf (interK hdist n (m1 + m2)) (SmallX.EX.σD hdist w (n + (m1 + m2))) tM with hMg
  have e1 : ∀ (σ₁ : Equiv.Perm (Fin m1)) (σ₂ : Equiv.Perm (Fin m2)) (σ : Equiv.Perm (Fin n)),
      MgOf2 hdist n m1 m2 tM (A ∘ ⇑σ) (Fin.append (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)) =
      (interK hdist m1 m2 (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)).bind (Mg (A ∘ ⇑σ)) := by
    intro σ₁ σ₂ σ; unfold MgOf2; rw [append_castAdd, append_natAdd]
  simp only [e1]
  set U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  set U1 := PMF.uniformOfFintype (Equiv.Perm (Fin m1))
  set U2 := PMF.uniformOfFintype (Equiv.Perm (Fin m2))
  calc (U1.bind fun σ₁ => U2.bind fun σ₂ => U.bind fun σ =>
          (interK hdist m1 m2 (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)).bind (Mg (A ∘ ⇑σ)))
      = (U1.bind fun σ₁ => U.bind fun σ => U2.bind fun σ₂ =>
          (interK hdist m1 m2 (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)).bind (Mg (A ∘ ⇑σ))) := by
        congr 1; funext σ₁; exact PMF.bind_comm _ _ _
    _ = (U.bind fun σ => U1.bind fun σ₁ => U2.bind fun σ₂ =>
          (interK hdist m1 m2 (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)).bind (Mg (A ∘ ⇑σ))) := PMF.bind_comm _ _ _
    _ = (U.bind fun σ => (U1.bind fun σ₁ => U2.bind fun σ₂ =>
          interK hdist m1 m2 (B₁ ∘ ⇑σ₁) (B₂ ∘ ⇑σ₂)).bind (Mg (A ∘ ⇑σ))) := by
        simp only [PMF.bind_bind]
    _ = (U.bind fun σ => ((PMF.uniformOfFintype (Equiv.Perm (Fin (m1 + m2)))).map
          fun ρ : Equiv.Perm (Fin (m1 + m2)) => Fin.append B₁ B₂ ∘ ⇑ρ).bind (Mg (A ∘ ⇑σ))) := by
        rw [hI]
    _ = (U.bind fun σ => (PMF.uniformOfFintype (Equiv.Perm (Fin (m1 + m2)))).bind
          fun ρ : Equiv.Perm (Fin (m1 + m2)) => Mg (A ∘ ⇑σ) (Fin.append B₁ B₂ ∘ ⇑ρ)) := by
        congr 1; funext σ; rw [PMF.bind_map]; rfl
theorem mergeOK2_congr {n m1 m2 : ℕ}
    {Mg Mg' : (Fin n → Elem w) → (Fin (m1 + m2) → Elem w) → PMF ((Fin n → Elem w) × Trace)}
    {ν : PMF Trace} (hM : MergeOK2 Mg ν)
    (h : ∀ X Y, cntR (Fin.append X Y) ≤ n → Mg' X Y = Mg X Y) : MergeOK2 Mg' ν := by
  intro A C B₁ B₂ hSR
  have hc := cnt_of_same C A (Fin.append B₁ B₂) hSR
  rw [← hM A C B₁ B₂ hSR]
  congr 1; funext σ₁; congr 1; funext σ₂; congr 1; funext σ
  apply h
  rw [cntR_append, cntR_append, cntR_comp, cntR_comp, cntR_comp]
  rw [cntR_append, cntR_append] at hc
  exact hc
theorem mergeOK2_w (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (n m1 m2 A T0 BW : ℕ) (hn : 1 ≤ n)
    (hA : 3 * n ≤ A) (hT : A + 3 * (m1 + m2) ≤ T0) (hL : n + (m1 + m2) < 2 ^ w)
    (hB1 : (c0I4 hdist w n (m1 + m2)).cost ≤ BW) (hB1' : (c0I4 hdist w m1 m2).cost ≤ BW)
    (hB2 : 2 ^ 1000 * 4 * (n + (m1 + m2)) ≤ BW) (tM : Trace) :
    MergeOK2 (Mgw2 (w := w) hdist n m1 m2 A T0 BW tM) (PMF.pure tM) :=
  mergeOK2_congr (mergeOK2_of hdist hw n m1 m2 hL tM)
    (fun X Y hc => Mgw2_good hdist hw n m1 m2 A T0 BW hn hA hT hL hB1 hB1' hB2 tM X Y hc)
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
theorem readArrAt_split (b m1 m2 : ℕ) (mem : Mem w) :
    readArrAt b (m1 + m2) mem = Fin.append (readArrAt b m1 mem) (readArrAt (b + 3 * m1) m2 mem) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]
    simp only [readArrAt, Fin.val_natAdd]
    congr 1; funext j; congr 1; ring
theorem findKey_isSome {m : ℕ} (S : Fin m → Elem w) (k : Word w) :
    (findKey S k).isSome = (firstMatch S k).isSome := by
  classical
  unfold findKey
  by_cases h : ∃ i v, S i = some (k, v)
  · rw [dif_pos h]
    rcases hfm : firstMatch S k with _ | v
    · obtain ⟨i, v, hi⟩ := h; exact absurd hi (firstMatch_none hfm i v)
    · rfl
  · rw [dif_neg h]
    rcases hfm : firstMatch S k with _ | v
    · rfl
    · obtain ⟨i, hi⟩ := firstMatch_some hfm; exact absurd ⟨i, v, hi⟩ h
theorem hS1_app {m1 m2 : ℕ} (S₁ : Fin m1 → Elem w) (S₂ : Fin m2 → Elem w) (hm1 : m1 ≤ m1 + m2)
    (k : Word w) :
    (findKey S₁ k).isSome = (firstMatch (fun i : Fin m1 => Fin.append S₁ S₂ (Fin.castLE hm1 i)) k).isSome := by
  have e : (fun i : Fin m1 => Fin.append S₁ S₂ (Fin.castLE hm1 i)) = S₁ := by
    funext i
    rw [show Fin.castLE hm1 i = Fin.castAdd m2 i from Fin.ext rfl, Fin.append_left]
  rw [e, findKey_isSome]
theorem hS12_app {m1 m2 : ℕ} (S₁ : Fin m1 → Elem w) (S₂ : Fin m2 → Elem w) (k : Word w) :
    (firstMatch (Fin.append S₁ S₂) k).isSome = ((findKey S₁ k).isSome || (findKey S₂ k).isSome) := by
  rw [firstMatch_append, findKey_isSome, findKey_isSome]
  rcases firstMatch S₁ k <;> rfl
noncomputable def mkP (hdist : OptShuffleAux.DistStmt) (n m1 m2 A D BW : ℕ) : WP w :=
  ⟨n, m1 + m2, m1, A, D, CCo (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW),
    CCo (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW),
    6 * (m1 + m2), mergeC2 hdist n m1 m2 A (A + 3 * (m1 + m2)) BW⟩
noncomputable def Ctot (hdist : OptShuffleAux.DistStmt) (n m1 m2 A BW : ℕ) : ℕ :=
  6 * (m1 + m2) + CCo (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW) + 4
def fBw (n m A D : ℕ) (t : Trace) : Trace := shT A D t ++ loopTr (3 * n) A m
def fLw (m A D : ℕ) (t : Trace) : Trace := loopTr A A m ++ shT A D t
section main
variable (hdist : OptShuffleAux.DistStmt) (n m1 m2 A D BW : ℕ) (M : Machine w 990) (f : ℕ)
  (hw : 3 ≤ w) (hA : 3 * n + 3 * (m1 + m2) ≤ A) (hD : 3 * (m1 + m2) ≤ D) (hm : m1 + m2 < 2 ^ w)
  (hL : n + (m1 + m2) < 2 ^ w) (hB1 : (c0I4 hdist w n (m1 + m2)).cost ≤ BW)
  (hB1' : (c0I4 hdist w m1 m2).cost ≤ BW) (hB2 : 2 ^ 1000 * 4 * (n + (m1 + m2)) ≤ BW)
  (hCC : CCo (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW) < 2 ^ w * 2 ^ w)
  (h6m : 6 * (m1 + m2) < 2 ^ w * 2 ^ w)
  (hlen : (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW).length < 2 ^ w * 2 ^ w)
  (hk : OblivCircuit.Circuit.MaxArity (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW) 512)
  (hms : OblivCircuit.Circuit.MaxSample (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW) (2 ^ w))
  (h2k : ∀ g ∈ (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW), 2 * g.k + 2 < 2 ^ w)
include hw hA hD hm hL hB1 hB1' hB2 hCC h6m hlen hk hms h2k in
theorem hW_main (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWith (W (mkP hdist n m1 m2 A D BW) M) (f + Ctot (w := w) hdist n m1 m2 A BW) O a T π =
      (realWithG m1 m2 (fmRule w m1 m2) M f O (aIn (fLw (m1 + m2) A D) a) T π).bind
        (Gk (fBw n (m1 + m2) A D) (fLw (m1 + m2) A D) (shT A D)
          (Mgw2 hdist n m1 m2 A (A + 3 * (m1 + m2)) BW
            (PerfORAM.EmbedR.circTrace (mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW))) a) := by
  set P : WP w := mkP hdist n m1 m2 A D BW with hP
  set cM := mergeC2 (w := w) hdist n m1 m2 A (A + 3 * (m1 + m2)) BW with hcM
  set tM := PerfORAM.EmbedR.circTrace cM with htM
  set fW := f + Ctot (w := w) hdist n m1 m2 A BW with hfW
  have ePn : P.n = n := rfl
  have ePm : P.m = m1 + m2 := rfl
  have ePA : P.A = A := rfl
  have hfB : fW = P.pB + 2 + (f + (6 * P.m + 2)) := by
    simp only [hfW, Ctot, hP, mkP]; omega
  have hfL : fW = P.pL + 2 + (6 * P.m + 1) + (f + 1) := by
    simp only [hfW, Ctot, hP, mkP]; omega
  have hfE : fW = P.pE + 2 + (f + (CCo P.cM + 2)) := by
    simp only [hfW, Ctot, hP, mkP]; omega
  have hA' : 3 * P.n + 3 * P.m ≤ P.A := hA
  have hD' : 3 * P.m ≤ P.D := hD
  have hm' : P.m < 2 ^ w := hm
  have hpB : P.pB < 2 ^ w * 2 ^ w := hCC
  have hpL : P.pL < 2 ^ w * 2 ^ w := hCC
  have hpE : P.pE < 2 ^ w * 2 ^ w := h6m
  have hcl : P.cM.length < 2 ^ w * 2 ^ w := hlen
  have hck : OblivCircuit.Circuit.MaxArity P.cM 512 := hk
  have hcs : OblivCircuit.Circuit.MaxSample P.cM (2 ^ w) := hms
  have hc2 : ∀ g ∈ P.cM, 2 * g.k + 2 < 2 ^ w := h2k
  have hm1 : P.m1 ≤ P.m := Nat.le_add_right m1 m2
  have hsplit : ∀ x : Mem w, readArrAt (3 * P.n) P.m x =
      Fin.append (readArrAt (3 * n) m1 x) (readArrAt (3 * n + 3 * m1) m2 x) :=
    fun x => readArrAt_split (3 * n) m1 m2 x
  have hz : ∀ a', P.A ≤ a' → a' < P.A + P.D → loadArr (a.input ∘ π) a' = Word.zero w := by
    intro a' h1 _; simp only [loadArr]; rw [dif_neg (by rw [ePA] at h1; omega)]
  obtain ⟨BR, hBR, hb⟩ := build_run P M O hw hA' hD' hm' hpB (fun _ => Word.zero w)
    (fun _ => Word.zero w) relR_zero (loadArr (a.input ∘ π)) hz f
  rw [← hfB, loadArr_comp_sh P.A P.D (by rw [ePA]; omega)] at hb
  simp only [hsplit] at hb
  unfold realWith realWithG
  rw [hb, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext o
  rcases o with _ | ⟨ri1, mi1, tb⟩
  · simp [Gk]
  simp only [Function.comp_apply, Option.map_some]
  unfold contG
  simp only [PMF.bind_bind]
  rw [hfL]
  refine lookups_sim P M O hw hD' hm' hpL f (fLw (m1 + m2) A D) (fun t => rfl) a
    (Fin.append (readArrAt (3 * n) m1 mi1) (readArrAt (3 * n + 3 * m1) m2 mi1))
    (readArrAt (3 * n) m1 mi1) (readArrAt (3 * n + 3 * m1) m2 mi1) hm1
    (fun k => hS1_app _ _ hm1 k) (fun k => hS12_app _ _ k) _ _ ?_ ?_ T (BR ri1 mi1) ri1 mi1 []
    (hBR ri1 mi1)
  · simp [Gk]
  intro rW' ri' mi' h' hR'
  dsimp only
  rw [← hfL, hfE, extract_run P M O hw hpE hcl hck hcs hc2 rW' ri' hR' _ f, mg_comp, PMF.map_bind,
    PMF.bind_map]
  congr 1
  funext o
  rcases o with _ | ⟨ri3, mi3, te⟩
  · simp only [Function.comp_apply, PMF.pure_map]; rfl
  simp only [Function.comp_apply, Gk, mg_mg]
  rw [← readArr_mg (n := n) A D (by omega) (privM A (m1 + m2)
      (Fin.append (readArrAt (3 * n) m1 mi1) (readArrAt (3 * n + 3 * m1) m2 mi1))
      (queried (aIn (fLw (m1 + m2) A D) a) h')) mi3,
    ← privM_dec hw A D (m1 + m2) hD
      (Fin.append (readArrAt (3 * n) m1 mi1) (readArrAt (3 * n + 3 * m1) m2 mi1))
      (queried (aIn (fLw (m1 + m2) A D) a) h') mi3,
    Mgw2_eq hdist n m1 m2 A (A + 3 * (m1 + m2)) BW (by omega) le_rfl hL hB1 hB1' hB2 tM,
    PMF.map_comp, PMF.map_comp]
  rfl
end main
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivHT OblivHT2
variable {w K n : ℕ}
theorem lookups_prefix (ans : Option (Word w) → Option (Word w) → Option (Word w))
    (cmd : Option (Word w) → Fin 3 → Word w) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (h0 : LHist w) (r' : Regs w K) (mem' : Mem w)
      (h : LHist w), some (r', mem', h) ∈ (realLookupsG ans cmd M fuel O a T r mem h0).support →
        ∃ h1, h = h0 ++ h1 ∧ h1.length = T
  | 0, r, mem, h0, r', mem', h, hy => by
    simp only [realLookupsG, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hy
    exact ⟨[], by rw [hy.2.2, List.append_nil], rfl⟩
  | T + 1, r, mem, h0, r', mem', h, hy => by
    simp only [realLookupsG] at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨z, -, hz⟩ := hy
    rcases z with _ | ⟨r1, m1, tr⟩
    · simp at hz
    · obtain ⟨h1, rfl, hl⟩ := lookups_prefix ans cmd M fuel O a T r1 m1 _ r' mem' h hz
      exact ⟨(ans (a.next h0) (answer r1), tr) :: h1, by simp, by simp [hl]⟩
theorem lookups_replay (ans₁ ans₂ : Option (Word w) → Option (Word w) → Option (Word w))
    (cmd : Option (Word w) → Fin 3 → Word w) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a b : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (h0 h0' : LHist w) (r' : Regs w K) (mem' : Mem w)
      (h : LHist w), some (r', mem', h) ∈ (realLookupsG ans₁ cmd M fuel O a T r mem h0).support →
        h0'.length = h0.length →
        (∀ hX : LHist w, h0.length ≤ hX.length → hX.length < h.length →
          b.next hX = a.next (h.take hX.length)) →
        ∃ hX, some (r', mem', hX) ∈ (realLookupsG ans₂ cmd M fuel O b T r mem h0').support ∧
          hX.map Prod.snd = h0'.map Prod.snd ++ (h.drop h0.length).map Prod.snd
  | 0, r, mem, h0, h0', r', mem', h, hy, _, _ => by
    simp only [realLookupsG, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, rfl⟩ := hy
    refine ⟨h0', ?_, ?_⟩
    · simp [realLookupsG]
    · simp
  | T + 1, r, mem, h0, h0', r', mem', h, hy, hlen, hb => by
    have hy0 := hy
    simp only [realLookupsG] at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz0, hz⟩ := hy
    rcases z with _ | ⟨r1, m1, tr⟩
    · simp at hz
    · obtain ⟨h1, hh, hl⟩ := lookups_prefix ans₁ cmd M fuel O a T r1 m1 _ r' mem' h hz
      have hq : b.next h0' = a.next h0 := by
        rw [hb h0' (by omega) (by rw [hh]; simp [hlen]), hlen, hh]
        simp
      obtain ⟨hX, hXm, hXt⟩ := lookups_replay ans₁ ans₂ cmd M fuel O a b T r1 m1 _
        (h0' ++ [(ans₂ (b.next h0') (answer r1), tr)]) r' mem' h hz (by simp [hlen])
        (fun hX h1 h2 => hb hX (by simp at h1; omega) h2)
      refine ⟨hX, ?_, ?_⟩
      · simp only [realLookupsG]
        rw [PMF.mem_support_bind_iff]
        exact ⟨some (r1, m1, tr), by rw [hq]; exact hz0, hXm⟩
      · rw [hXt, hh]
        simp
theorem realWithG_replay {m₁ m₂ : ℕ} (ansF₁ ansF₂ : AnsF w m₁ m₂) (M : Machine w K) (fuel : ℕ)
    (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
    (x : OutcomeX w n m₁ m₂) (hx : some x ∈ (realWithG m₁ m₂ ansF₁ M fuel O a T π).support) :
    ∃ (b : OblivHT.Adversary w n) (x' : OutcomeX w n m₁ m₂),
      some x' ∈ (realWithG m₁ m₂ ansF₂ M fuel O b T π).support ∧ x'.1 = x.1 ∧
      x'.2.2.2.1.map Prod.snd = x.2.2.2.1.map Prod.snd ∧ x'.2.2.2.2.2 = x.2.2.2.2.2 := by
  let b : OblivHT.Adversary w n := ⟨a.input, fun hX => a.next (x.2.2.2.1.take hX.length)⟩
  unfold realWithG at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  rcases s with _ | s
  · simp at hx
  unfold contG at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨z, hz, hx⟩ := hx
  rcases z with _ | ⟨r2, mem2, h⟩
  · simp at hx
  simp only [PMF.support_map, Set.mem_image] at hx
  obtain ⟨u, hu, hux⟩ := hx
  rcases u with _ | ⟨r3, mem3, te⟩
  · simp at hux
  simp only [Option.some.injEq] at hux
  subst hux
  obtain ⟨hX, hXm, hXt⟩ := lookups_replay _ (ansF₂ (readArrAt (3 * n) m₁ s.2.1)
    (readArrAt (3 * n + 3 * m₁) m₂ s.2.1)) _ M fuel O a b T s.1 s.2.1 [] [] r2 mem2 h hz rfl
    (fun hX _ _ => rfl)
  refine ⟨b, (s.2.2, readArrAt (3 * n) m₁ s.2.1, readArrAt (3 * n + 3 * m₁) m₂ s.2.1, hX,
    readArr n mem3, te), ?_, rfl, by simpa using hXt, rfl⟩
  unfold realWithG
  rw [PMF.mem_support_bind_iff]
  refine ⟨some s, hs, ?_⟩
  unfold contG
  rw [PMF.mem_support_bind_iff]
  refine ⟨some (r2, mem2, hX), hXm, ?_⟩
  simp only [PMF.support_map, Set.mem_image]
  exact ⟨some (r3, mem3, te), hu, rfl⟩
theorem cost_of_spec {K' m₁ m₂ : ℕ} {W : Machine w K'} {M : Machine w K} {fW f : ℕ}
    (fB fL fE : Trace → Trace)
    (Mg : (Fin n → Elem w) → (Fin (m₁ + m₂) → Elem w) → PMF ((Fin n → Elem w) × Trace))
    (hW : ∀ (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)),
      realWith W fW O a T π =
        (realWithG m₁ m₂ (fmRule w m₁ m₂) M f O (aIn fL a) T π).bind (Gk fB fL fE Mg a))
    {Cb Cl Ce : ℝ} {Sp : ℕ} (hX : HTCostX n m₁ m₂ M f Cb Cl Ce Sp) (cB cL cE cM : ℝ)
    (hfB : ∀ t : Trace, ((fB t).length : ℝ) ≤ t.length + cB)
    (hfL : ∀ t : Trace, ((fL t).length : ℝ) ≤ t.length + cL)
    (hfE : ∀ t : Trace, ((fE t).length : ℝ) ≤ t.length + cE)
    (hMgT : ∀ X Y z, z ∈ (Mg X Y).support → (z.2.length : ℝ) ≤ cM) :
    HTCost n W fW (Cb + cB) (Cl + cL) (Ce + cE + cM) := by
  intro O a T π y hy
  rw [hW, PMF.mem_support_bind_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  rcases x with _ | x
  · simp [Gk] at hy
  obtain ⟨tb, S₁, S₂, h, out, te⟩ := x
  simp only [Gk, PMF.support_map, Set.mem_image, Option.some.injEq] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨b, x', hx', h1, h2, h3⟩ := realWithG_replay (fmRule w m₁ m₂) combAnswer M f O
    (aIn fL a) T π _ hx
  rw [← realWithX_eq] at hx'
  obtain ⟨c1, c2, c3, -⟩ := hX O b T π x' hx'
  simp only at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · simp only
    rw [h1] at c1
    linarith [hfB tb]
  · intro q hq
    simp only [liftH, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    have : q0.2 ∈ x'.2.2.2.1.map Prod.snd := by rw [h2]; exact List.mem_map_of_mem hq0
    obtain ⟨q1, hq1, hq1e⟩ := List.mem_map.1 this
    have := c2 q1 hq1
    rw [hq1e] at this
    simp only
    linarith [hfL q0.2]
  · simp only [List.length_append, Nat.cast_add]
    rw [h3] at c3
    linarith [hfE te, hMgT _ _ p hp]
end WrapC
end
section
set_option autoImplicit false
namespace WrapC
open OblivRAM OblivRAMLib CombX.Wrap PerfORAM OblivHT OblivHT2
variable {w : ℕ}
theorem htcost_mono {n K : ℕ} {M : Machine w K} {fuel : ℕ} {Cb Cl Ce Cb' Cl' Ce' : ℝ}
    (h : HTCost n M fuel Cb Cl Ce) (h1 : Cb ≤ Cb') (h2 : Cl ≤ Cl') (h3 : Ce ≤ Ce') :
    HTCost n M fuel Cb' Cl' Ce' := by
  intro O a T π x hx
  obtain ⟨a1, a2, a3⟩ := h O a T π x hx
  exact ⟨a1.trans h1, fun p hp => (a2 p hp).trans h2, a3.trans h3⟩
theorem htsecure_mono {n K : ℕ} {M : Machine w K} {fuel : ℕ} {ε ε' : ℝ}
    (h : HTSecure n M fuel ε) (hε : ε ≤ ε') : HTSecure n M fuel ε' := by
  obtain ⟨Sim, hS⟩ := h
  exact ⟨Sim, fun a T ha => OblivRAMLib.close_mono (hS a T ha) hε⟩
theorem Mgw2_trace (hdist : OptShuffleAux.DistStmt) (n m1 m2 A T0 BW : ℕ) (tM : Trace)
    (X : Fin n → Elem w) (Y : Fin (m1 + m2) → Elem w) (z : (Fin n → Elem w) × Trace)
    (hz : z ∈ (Mgw2 hdist n m1 m2 A T0 BW tM X Y).support) : z.2 = tM := by
  unfold Mgw2 at hz
  split_ifs at hz
  · rw [PMF.support_map] at hz
    obtain ⟨M, -, rfl⟩ := hz
    rfl
  · unfold MgOf2 MgOf at hz
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨Z, -, hz⟩ := hz
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨Z', -, hz⟩ := hz
    rw [PMF.support_map] at hz
    obtain ⟨b, -, rfl⟩ := hz
    rfl
theorem mcost2_le (n m G : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) (hG : 64 ≤ G) :
    mcost n m (3 * n + 3 * m + 3 * m) (G * 4 * (n + m)) + 2 * (G * 4 * (n + m)) ≤ 70 * (G * n) := by
  unfold mcost
  have h1 : G * m ≤ G * n := Nat.mul_le_mul_left _ hm
  have h2 : 64 * n ≤ G * n := Nat.mul_le_mul_right _ hG
  have e : G * 4 * (n + m) = 4 * (G * n) + 4 * (G * m) := by ring
  rw [e]
  omega
theorem big_lt (n G w : ℕ) (hGw : 512 * G ≤ 2 ^ w) (hnw : n < 2 ^ w) (hG : 1 ≤ G) :
    280 * (G * n) < 2 ^ w * 2 ^ w := by
  have h1 : 280 * (G * n) ≤ (512 * G) * n := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have h2 : (512 * G) * n ≤ 2 ^ w * n := Nat.mul_le_mul_right _ hGw
  have h3 : 2 ^ w * n < 2 ^ w * 2 ^ w := Nat.mul_lt_mul_of_pos_left hnw (Nat.two_pow_pos w)
  omega
theorem log_ge (lam : ℕ) (hlam : 2 ^ 16 ≤ lam) : 16 ≤ Nat.log 2 lam :=
  Nat.le_log_of_pow_le (by norm_num) hlam
theorem m_le_n (l n : ℕ) (hl : 16 ≤ l) (hn : l ^ 11 ≤ n) : 8 * (l + 1) ≤ n := by
  have h1 : l ^ 2 ≤ l ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 8 * (l + 1) ≤ l ^ 2 := by rw [sq]; nlinarith
  omega
theorem w_ge (x w : ℕ) (hw : (10 * (x + 1)) ^ 4 ≤ w) : 10000 ≤ w := by
  have : 10 ^ 4 ≤ (10 * (x + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e : (10 : ℕ) ^ 4 = 10000 := by norm_num
  omega
theorem rl_build (c n X a : ℝ) (hc : 1 ≤ c) (hn : 1 ≤ n) (hX : 1 ≤ X) (ha : a ≤ 6 * n) :
    c * n * X + a ≤ 2 ^ 10 * c * n * X := by
  have h1 : 1 ≤ c * X := one_le_mul_of_one_le_of_one_le hc hX
  have h2 : n ≤ c * n * X := by nlinarith
  nlinarith
theorem rl_lookup (c t a : ℝ) (hc : 1 ≤ c) (ht : 1 ≤ t) (ha : a ≤ 48 * t) :
    c + a ≤ 2 ^ 10 * c * t := by nlinarith
theorem rl_extract (c n X b : ℝ) (hc : 1 ≤ c) (hn : 0 ≤ n) (hX : 1 ≤ X) (hb : b ≤ c * n) :
    c * n * X + 0 + b ≤ 2 ^ 10 * c * n * X := by
  have h2 : c * n ≤ c * n * X := le_mul_of_one_le_right (by positivity) hX
  nlinarith
theorem rl_small (a c t : ℝ) (h : a ≤ c) (hc : 0 ≤ c) (ht : 1 ≤ t) : a ≤ c * t := by nlinarith
theorem wrap_large (hdist : OptShuffleAux.DistStmt) (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam)
    (hn : (Nat.log 2 lam) ^ 11 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1150 * ((Nat.log 2 lam : ℝ) + 1))
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) ∧
      HTSecure n M fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  obtain ⟨Mx, fx, hx⟩ := OptHT.comb_ht_x w n lam hlam hn hnw hw
  obtain ⟨-, hC, hS⟩ := hx 0 (Nat.two_pow_pos w)
  have hl16 := log_ge lam hlam
  have hmn0 := m_le_n _ n hl16 hn
  have hw10 := w_ge _ w hw
  set l := Nat.log 2 lam with hldef
  set m1 := 4 * (l + 1) with hm1def
  have hn1 : 1 ≤ n := by omega
  have hmn : m1 + m1 ≤ n := by omega
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ 1002 := ⟨_, rfl⟩
  have hG64 : 64 ≤ G := by
    rw [hG]; exact le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hGw : 512 * G ≤ 2 ^ w := by
    rw [hG, show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw3 : 3 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  have hnw' : n < 2 ^ w := by omega
  have hL : n + (m1 + m1) < 2 ^ w := by omega
  have hm : m1 + m1 < 2 ^ w := by omega
  set A := 3 * n + 3 * (m1 + m1) with hAdef
  set D := 3 * (m1 + m1) with hDdef
  set BW := G * 4 * (n + (m1 + m1)) with hBW
  have hB1 : (c0I4 hdist w n (m1 + m1)).cost ≤ BW := by
    rw [hBW, hG]; exact (c0I4_spec hdist n (m1 + m1) hL).2.2.1
  have hB1' : (c0I4 hdist w m1 m1).cost ≤ BW := by
    have := (c0I4_spec hdist m1 m1 hm).2.2.1
    rw [hBW, hG]
    exact this.trans (Nat.mul_le_mul_left _ (by omega))
  have hB2 : 2 ^ 1000 * 4 * (n + (m1 + m1)) ≤ BW := by
    rw [hBW, hG]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have hres := res8_merge2 hdist n m1 m1 A (A + 3 * (m1 + m1)) BW (by omega) le_rfl hL hB1 hB1' hB2
  obtain ⟨r1, r2, r3, r4, -⟩ := hres
  have hmc := mcost2_le n (m1 + m1) G hn1 hmn hG64
  set cM := mergeC2 (w := w) hdist n m1 m1 A (A + 3 * (m1 + m1)) BW with hcM
  have hcost : OblivCircuit.Circuit.cost cM ≤ 70 * (G * n) := r3.trans hmc
  have hlen' : cM.length ≤ 70 * (G * n) := r4.trans hmc
  have hbig2 := big_lt n G w hGw hnw' (by omega)
  have hCC : CCo cM < 2 ^ w * 2 ^ w := by unfold CCo; omega
  have h6m : 6 * (m1 + m1) < 2 ^ w * 2 ^ w := by
    have : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)
    omega
  have hlen : cM.length < 2 ^ w * 2 ^ w := by omega
  have hk : OblivCircuit.Circuit.MaxArity cM 512 := fun g hg => le_trans (r1 g hg) (by norm_num)
  have h32 : 32 ≤ 2 ^ w := by omega
  have h2k : ∀ g ∈ cM, 2 * g.k + 2 < 2 ^ w := by
    intro g hg; have := r1 g hg; omega
  have hW := hW_main hdist n m1 m1 A D BW (Mx 0) fx hw3 le_rfl le_rfl hm hL hB1 hB1' hB2 hCC h6m
    hlen hk r2 h2k
  set tM := PerfORAM.EmbedR.circTrace cM with htM
  have htMl : (tM.length : ℝ) ≤ 2 * (70 * (G * n) : ℕ) := by
    rw [htM, PerfORAM.EmbedR.circTrace_length]; exact_mod_cast Nat.mul_le_mul_left 2 hcost
  have hX : (1 : ℝ) ≤ 1 + (Nat.clog 2 n : ℝ) / (l : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) / (l : ℝ) ^ 2 :=
      div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc : (1 : ℝ) ≤ 2 ^ 1140 := one_le_pow₀ (by norm_num)
  have e : (2 : ℝ) ^ 1150 = 2 ^ 10 * 2 ^ 1140 := by rw [← pow_add]
  refine ⟨W (mkP hdist n m1 m1 A D BW) (Mx 0), fx + Ctot (w := w) hdist n m1 m1 A BW, ?_, ?_⟩
  · have hco := cost_of_spec (fBw n (m1 + m1) A D) (fLw (m1 + m1) A D) (shT A D)
      (Mgw2 hdist n m1 m1 A (A + 3 * (m1 + m1)) BW tM) hW hC
      (6 * (m1 + m1) : ℕ) (6 * (m1 + m1) : ℕ) 0 (2 * (70 * (G * n) : ℕ))
      (fun t => by simp [fBw, shT_length, loopTr_length])
      (fun t => by simp [fLw, shT_length, loopTr_length]; linarith)
      (fun t => by simp [shT_length])
      (fun X Y z hz => by rw [Mgw2_trace hdist n m1 m1 A (A + 3 * (m1 + m1)) BW tM X Y z hz]; exact htMl)
    apply htcost_mono hco
    ·
      have hm' : ((6 * (m1 + m1) : ℕ) : ℝ) ≤ 6 * n := by
        exact_mod_cast Nat.mul_le_mul_left 6 hmn
      rw [e]; exact rl_build _ _ _ _ hc hn' hX hm'
    ·
      have hm' : ((6 * (m1 + m1) : ℕ) : ℝ) ≤ 48 * ((l : ℝ) + 1) := by
        have : 6 * (m1 + m1) = 48 * (l + 1) := by omega
        rw [this]; push_cast; linarith
      have hs' : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      rw [e]; exact rl_lookup _ _ _ hc hs' hm'
    ·
      have eG : (G : ℝ) = 2 ^ 1002 := by rw [hG, Nat.cast_pow, Nat.cast_ofNat]
      have e1 : ((70 * (G * n) : ℕ) : ℝ) = 70 * ((2 : ℝ) ^ 1002 * n) := by
        rw [Nat.cast_mul, Nat.cast_mul, eG, Nat.cast_ofNat]
      have e2 : (2 : ℝ) ^ 1140 = 2 ^ 138 * 2 ^ 1002 := by rw [← pow_add]
      have h8 : (140 : ℝ) ≤ 2 ^ 138 :=
        le_trans (by norm_num : (140 : ℝ) ≤ 2 ^ 8) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have hY : (0 : ℝ) ≤ 2 ^ 1002 * n := mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg n)
      have hb : (2 : ℝ) * ((70 * (G * n) : ℕ) : ℝ) ≤ 2 ^ 1140 * n := by
        rw [e1, e2, mul_assoc]
        calc (2 : ℝ) * (70 * ((2 : ℝ) ^ 1002 * (n : ℝ))) = 140 * ((2 : ℝ) ^ 1002 * (n : ℝ)) := by ring
          _ ≤ 2 ^ 138 * ((2 : ℝ) ^ 1002 * (n : ℝ)) := mul_le_mul_of_nonneg_right h8 hY
      rw [e]; exact rl_extract _ _ _ _ hc (Nat.cast_nonneg n) hX hb
  · exact secure_of_spec (fBw n (m1 + m1) A D) (fLw (m1 + m1) A D) (shT A D)
      (Mgw2 hdist n m1 m1 A (A + 3 * (m1 + m1)) BW tM) (PMF.pure tM)
      (mergeOK2_w hdist hw1 n m1 m1 A (A + 3 * (m1 + m1)) BW hn1 (by omega) le_rfl hL hB1 hB1' hB2 tM)
      hW hS
theorem comb_ht_main (hdist : OptShuffleAux.DistStmt) (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam)
    (hn : (Nat.log 2 lam) ^ 11 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1150 * ((Nat.log 2 lam : ℝ) + 1))
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) ∧
      HTSecure n M fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  by_cases h : 4 * n ≤ 2 ^ 1150
  · have hw10 := w_ge _ w hw
    have hnw' : n < 2 ^ w := by
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    have h4 : ((4 * n : ℕ) : ℝ) ≤ ((2 ^ 1150 : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at h4
    clear h
    obtain ⟨M, fuel, hC, hS⟩ := OblivRAMLib.ScanHT.scan_ht w n (by omega) hnw'
    have hX : (0 : ℝ) ≤ 2 ^ 1150 := by positivity
    have hs' : (1 : ℝ) ≤ (Nat.log 2 lam : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg (Nat.log 2 lam) : (0 : ℝ) ≤ Nat.log 2 lam)]
    have hY : (0 : ℝ) ≤ 1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2 := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hε : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹ := by
      positivity
    have hB0 : (0 : ℝ) ≤ 2 ^ 1150 * (n : ℝ) * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg hX hn0) hY
    refine ⟨M, fuel, htcost_mono hC hB0 ?_ hB0, htsecure_mono hS hε⟩
    push_cast
    exact rl_small _ _ _ (by linarith) hX hs'
  · exact wrap_large hdist w n lam hlam hn hnw hw
end WrapC
end
open OblivRAM OblivHT OblivHT2
theorem solution(w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1150 * ((Nat.log 2 lam : ℝ) + 1))
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) ∧
      HTSecure n M fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) :=
  WrapC.comb_ht_main (fun w s n hs mark hn => OptCompact.distribution w s n hs mark hn)
    w n lam hlam hn hnw hw
