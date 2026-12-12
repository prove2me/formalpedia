-- Prove2me | solution 1 for OptORAM.optorama_real_ctrl
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.319104+00:00
-- url     : https://prove2.me/submissions/cf8b78ea-70f0-4190-877d-f66faeb2c316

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
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.PProc
open OblivRAM Headline.Dict Headline.PExec
variable {w : ℕ} {σ : Type}
def qaexec : List (PIns σ w) → σ → Hist w → σ × List (LReq w)
  | [], s, _ => (s, [])
  | .up u :: p, s, h => qaexec p (u s) h
  | .acc q u :: p, s, h =>
    ((qaexec p (u s (h.headD (Word.zero w, [])).1 (h.headD (Word.zero w, [])).2) h.tail).1,
      q s :: (qaexec p (u s (h.headD (Word.zero w, [])).1 (h.headD (Word.zero w, [])).2) h.tail).2)
section run
variable {K : ℕ} (M : Machine w K) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
theorem qexec_supp : ∀ (p : List (PIns σ w)) (s : σ) (r : Regs w K) (m : Mem w)
    (s' : σ) (r' : Regs w K) (m' : Mem w) (hs : Hist w),
    some (s', r', m', hs) ∈ (qexec M O fP NP hNP p s r m).support →
      hs.length = cntQ p ∧ s' = (qaexec p s hs).1 := by
  intro p
  induction p with
  | nil =>
    intro s r m s' r' m' hs h
    simp only [qexec, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons i q ih =>
    intro s r m s' r' m' hs h
    cases i with
    | up u => exact ih _ _ _ _ _ _ _ h
    | acc a u =>
      simp only [qexec, PMF.mem_support_bind_iff] at h
      obtain ⟨o, -, ho⟩ := h
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨x, hx, hx'⟩ := ho
        rcases x with _ | ⟨s2, r2, m2, h2⟩
        · simp at hx'
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨rfl, -, -, rfl⟩ := hx'
          obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ _ hx
          refine ⟨by simp [cntQ, e1], ?_⟩
          simp only [qaexec, List.headD_cons, List.tail_cons]
          exact e2
theorem qexec_realRun (A : Adversary w NP) (T : ℕ) :
    ∀ (p : List (PIns σ w)) (s : σ) (r : Regs w K) (m : Mem w) (h0 : Hist w),
      (∀ h' : Hist w, h'.length < cntQ p →
        A (h0 ++ h') = toReq NP hNP ((qaexec p s h').2.getD h'.length (dReq w))) →
      realRun M fP O A (cntQ p + T) r m h0 =
        (qexec M O fP NP hNP p s r m).bind (qcont M O fP A T h0) := by
  intro p
  induction p with
  | nil =>
    intro s r m h0 _
    simp [cntQ, qexec, qcont]
  | cons i q ih =>
    intro s r m h0 hA
    cases i with
    | up u =>
      exact ih (u s) r m h0 (fun h' hh => by simpa [qaexec] using hA h' (by simpa [cntQ] using hh))
    | acc a u =>
      have h0A : A h0 = toReq NP hNP (a s) := by
        have := hA [] (by simp [cntQ]); simpa [qaexec] using this
      rw [show cntQ (PIns.acc a u :: q) + T = (cntQ q + T) + 1 by simp [cntQ]; omega]
      simp only [realRun, h0A, qexec, PMF.bind_bind]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp [qcont]
      · dsimp only
        rw [PMF.bind_map,
          ih (u s (r1 0) t1) r1 m1 (h0 ++ [(r1 0, t1)]) (fun h' hh => by
            have := hA ((r1 0, t1) :: h') (by simp [cntQ]; omega)
            simpa [qaexec] using this)]
        congr 1; funext x
        rcases x with _ | ⟨s2, r2, m2, h2⟩
        · rfl
        · simp [qcont]
def qadv (p : List (PIns σ w)) (s : σ) : Adversary w NP :=
  fun h => toReq NP hNP ((qaexec p s h).2.getD h.length (dReq w))
theorem qexec_realRun0 (p : List (PIns σ w)) (s : σ) (r : Regs w K) (m : Mem w) :
    realRun M fP O (qadv NP hNP p s) (cntQ p) r m [] =
      (qexec M O fP NP hNP p s r m).map (Option.map fun x => x.2.2.2) := by
  have h := qexec_realRun M O fP NP hNP (qadv NP hNP p s) 0 p s r m [] (fun h' _ => rfl)
  rw [Nat.add_zero] at h
  rw [h, PMF.map]
  congr 1; funext o
  rcases o with _ | ⟨s', r', m', hs⟩
  · rfl
  · simp [qcont, realRun]
theorem qexec_kernel {β : Type} (p : List (PIns σ w)) (s : σ) (r : Regs w K) (m : Mem w)
    (k : Option (σ × Hist w) → PMF β) :
    (qexec M O fP NP hNP p s r m).bind (fun o => k (o.map fun x => (x.1, x.2.2.2))) =
      (realRun M fP O (qadv NP hNP p s) (cntQ p) r m []).bind
        (fun oh => k (oh.map fun hs => ((qaexec p s hs).1, hs))) := by
  rw [qexec_realRun0, PMF.bind_map]
  refine (bind_congr_supp' _ _ _ fun o ho => ?_).symm
  rcases o with _ | ⟨s', r', m', hs⟩
  · rfl
  · simp only [Function.comp, Option.map_some]
    rw [(qexec_supp M O fP NP hNP p s r m s' r' m' hs ho).2]
end run
end Headline.PProc
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem sv_succ (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (j : ℕ) (hj : j < 990) :
    Function.update (svMem sb r mem j) (sb + j) (r (wI j)) = svMem sb r mem (j + 1) := by
  funext x
  simp only [svMem, Function.update_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega | (subst h1; congr 2; omega)
theorem setLx_wI (r : Regs w 1021) (i j : ℕ) (hj : j < 990) : setLx r i (wI j) = r (wI j) := by
  simp only [setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; rw [wI_val hj] at this; simp [lxR, cR] at this; omega
section loops
variable (N : Machine w 1021) (O : Oracle w) (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021)
  (hw : 990 < 2 ^ w)
include hw in
theorem det_sv (r0 : Regs w 1021) (mem : Mem w)
    (hS : ∀ i ≤ 990, N.step (setLx r0 i) = svOp sb nxt (setLx r0 i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx r0 990)) (svMem sb r0 mem 990) (svTr sb 990) 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx r0 j) (svMem sb r0 mem j)
      (setLx r0 (j + 1)) (svMem sb r0 mem (j + 1)) [(true, sb + j)] 1 := by
    intro j hj
    have hx := lx_setLx r0 (i := j) (by omega)
    have hst : N.step (setLx r0 j) = .write (sb + j) (r0 (wI j)) (setLx r0 (j + 1)) := by
      rw [hS j (by omega), svOp, if_pos (by omega), hx, setLx_wI r0 j j hj]
      simp only [setLx, Function.update_idem]
    have := DetExec.write (O := O) (m := svMem sb r0 mem j) hst (DetExec.refl _ _)
    rw [sv_succ sb r0 mem j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx r0 j) (fun j => svMem sb r0 mem j)
    (fun j => [(true, sb + j)]) 1 990 hit
  have hst : N.step (setLx r0 990) = .sample 1 Nat.one_pos (fun _ => nxt (setLx r0 990)) := by
    rw [hS 990 le_rfl, svOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ (svMem sb r0 mem 990))
  have h0 : svMem sb r0 mem 0 = mem := by funext x; simp only [svMem]; rw [if_neg (by omega)]
  have := h1.trans h2
  simp only [h0] at this
  refine this.cast ?_ (by norm_num)
  rw [List.append_nil, flatMap_single]; rfl
end loops
section call
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccW (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (N.run O F (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
include hsel hdep in
theorem ccall_ge (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
    (sb F f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (r0 : Regs w 1021) (mem : Mem w)
    (hL : ∀ i ≤ 990, N.step (setLx (ldW sb r0 mem i) i) = ldOp sb nxt (setLx (ldW sb r0 mem i) i))
    (hselL : sel (nxt (setLx (ldW sb r0 mem 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i)) :
    LeS (ccW N O c sb F nxt2 (nxt (setLx (ldW sb r0 mem 990) 990)) mem f)
      (N.run O (991 + (f + 1 + (991 + F))) (setLx r0 0) mem) := by
  set rL := nxt (setLx (ldW sb r0 mem 990) 990) with hrL
  rw [run_det (det_ld N O sb nxt hw r0 mem hL)]
  have hge := run_gcall_ge hC9 (le_refl 990) N sel hsel hdep O c hC (991 + F) f rL mem hselL
  have e : ccW N O c sb F nxt2 rL mem f =
      ((c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind (gcontK N O (991 + F) c rL mem)).map
        (Machine.appendOut (ldTr sb 990)) := by
    rw [PMF.map_bind]
    simp only [ccW]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [gcontK, Machine.appendOut, PMF.pure_map]
    · simp only [gcontK]
      split_ifs with hg
      · have h0 : setLx (gpost c rL ri ti.length) 0 = gpost c rL ri ti.length := by
          simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
        have hd := det_sv N O sb nxt2 hw (gpost c rL ri ti.length) (merge c.base c.Sp mem mi)
          (hS ri ti.length)
        rw [h0] at hd
        rw [run_det hd, PMF.map_comp, PMF.map_comp, appendOut_appendOut, appendOut_appendOut,
          List.append_assoc]
      · simp [Machine.appendOut, PMF.pure_map]
  rw [e]
  exact leS_map _ _ hge _
end call
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall
variable {w : ℕ}
noncomputable def glK (G : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))) :
    GOp w → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | .rd a u, j, r, m => (G (nxL r j (u (getDS r) (m a))) m).map (Machine.appendOut [(false, a)])
  | .wr a v, j, r, m => (G (nxL r j (getDS r)) (Function.update m a (v (getDS r)))).map
      (Machine.appendOut [(true, a)])
  | .nop, j, r, m => G (nxL r j (getDS r)) m
theorem glue_run (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j F : ℕ) (r : Regs w 1021)
    (m : Mem w) (hs : N.step r = glOp g j r) :
    N.run O (1 + F) r m = glK (N.run O F) g j r m := by
  cases g with
  | rd a u =>
    have h := run_det (DetExec.read (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | wr a v =>
    have h := run_det (DetExec.write (O := O) (m := m) hs (DetExec.refl _ _)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | nop =>
    have h := run_det (DetExec.skip (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega, appendOut_nil, PMF.map_id] at h
    exact h
theorem glK_mono (G G' : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace)))
    (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (h : ∀ s m', LeS (G (nxL r j s) m') (G' (nxL r j s) m')) :
    LeS (glK G g j r m) (glK G' g j r m) := by
  cases g with
  | rd a u => exact leS_map _ _ (h _ _) _
  | wr a v => exact leS_map _ _ (h _ _) _
  | nop => exact h _ _
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  simp only [lxOf]; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
theorem stab_setLx_iff (r : Regs w 1021) (i : ℕ) : pcOf (setLx r i) = pcOf r ∧
    mdOf (setLx r i) = mdOf r := by
  simp only [pcOf, mdOf, setLx]
  exact ⟨by rw [Function.update_of_ne (by decide)], by rw [Function.update_of_ne (by decide)]⟩
theorem lx_nxL (r : Regs w 1021) {j : ℕ} (hj : j + 1 < 2 ^ w) (s : DS w) :
    lxOf (nxL r j s) = j + 1 := by
  simp only [nxL, lxOf, setPc]; rw [Function.update_of_ne (by decide)]
  exact lx_setLx _ hj
theorem pc_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : pcOf (nxL r j s) = 0 := by
  simp only [nxL]; exact pc_setPc _ (Nat.two_pow_pos w)
theorem md_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : mdOf (nxL r j s) = mdOf r := by
  simp only [nxL]; rw [md_setPc, (stab_setLx_iff _ _).2, md_setDS]
theorem lx_ext (r : Regs w 1021) (x : Regs w 960) : lxOf (ext r x) = lxOf r := by
  simp only [lxOf]; rw [ext_hi r x lxR (by decide)]
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (F : ℕ)
noncomputable def lpW : ℕ → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | 0, _, r, mem => N.run O F r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpW k (j + 1)) (g j) j r' m') (q j) r mem)
def lfuel : ℕ → ℕ → ℕ
  | 0, _ => F
  | k + 1, j => dfuel (1 + lfuel k (j + 1)) fP (q j)
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hInP hInX in
theorem inP_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) (h : InP r) : InP (nxL r j s) := by
  simp only [nxL]
  exact hInP _ _ (stab_setPc _ _) (hInX _ _ (hInP _ _ (stab_setDS _ _) h))
include hInP hInX hst hgl hw hlen hn hC hI in
theorem loop_ge : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j →
    pcOf r = 0 → mdOf r = 0 →
    LeS (lpW N O fP MP base Sp C NP hNP q g F k j r mem) (N.run O (lfuel fP q F k j) r mem) := by
  intro k
  induction k with
  | zero => intro j r mem _ _ _ _ _; exact leS_refl _
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    have hD := dop_ge_pexec N O (1 + lfuel fP q F k (j + 1)) fP MP base Sp C NP hNP (q j)
      (fun r => InP r ∧ lxOf r = j)
      (fun r r' hs h => ⟨hInP r r' hs h.1, (lx_stab hs).trans h.2⟩)
      (fun r h1 h2 => hst j r hj h1.1 h1.2 h2) hw (hlen j hj) hC (q j) r mem ⟨hP, hx⟩ hm
      (by rw [hpc]; rfl) (hI j hj _ (bd_getDS r))
    refine leS_trans ?_ hD
    rw [dk_eq]
    simp only [lpW]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e2 : lxOf r' = j := by rw [lx_ext, lx_stab d1, hx]
        have e3 : pcOf r' = (q j).length := by rw [pc_ext, d2, hpc, Nat.zero_add]
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        rw [glue_run N O (g j) j _ r' _ (hgl j r' hj e1 e2 e3 e4)]
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
end loop
theorem allSt_qX (a0 j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qX a0 j) s :=
  ⟨h, fun _ => h⟩
theorem allSt_qB (bB j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qB bB j) s := by
  cases j with
  | zero => exact h
  | succ j => exact ⟨h, h⟩
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
theorem z_succ (r : Regs w 1021) (j : ℕ) (hj : j < 990) :
    setLx (Function.update (setLx (zW r j) j) (wI j) (Word.zero w)) (j + 1) =
      setLx (zW r (j + 1)) (j + 1) :=
  ld_succ 0 r (fun _ => Word.zero w) j hj
section zloop
variable (N : Machine w 1021) (O : Oracle w) (nxt : Regs w 1021 → Regs w 1021) (hw : 990 < 2 ^ w)
include hw in
theorem det_z (r0 : Regs w 1021) (mem : Mem w)
    (hZ : ∀ i ≤ 990, N.step (setLx (zW r0 i) i) = zOp nxt (setLx (zW r0 i) i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx (zW r0 990) 990)) mem [] 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx (zW r0 j) j) mem
      (setLx (zW r0 (j + 1)) (j + 1)) mem [] 1 := by
    intro j hj
    have hx := lx_setLx (zW r0 j) (i := j) (by omega)
    have hst : N.step (setLx (zW r0 j) j) = .sample 1 Nat.one_pos
        (fun _ => setLx (Function.update (setLx (zW r0 j) j) (wI j) (Word.zero w)) (j + 1)) := by
      rw [hZ j (by omega), zOp, if_pos (by omega), hx]
    have := DetExec.skip (O := O) hst (DetExec.refl _ mem)
    rw [z_succ r0 j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx (zW r0 j) j) (fun _ => mem)
    (fun _ => []) 1 990 hit
  have hst : N.step (setLx (zW r0 990) 990) =
      .sample 1 Nat.one_pos (fun _ => nxt (setLx (zW r0 990) 990)) := by
    rw [hZ 990 le_rfl, zOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ mem)
  have := h1.trans h2
  have e0 : zW r0 0 = r0 := ldW_zero 0 r0 _
  simp only [e0] at this
  refine this.cast ?_ (by norm_num)
  simp
end zloop
end Headline.BCall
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
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
instance instNeZeroNatMWord_solutions (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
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
namespace Headline.CPhase
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe Headline.Regmap Headline.GCall Headline.CCall Headline.BCall PerfORAM.EmbedR
variable {w : ℕ}
theorem kept_cR (i : ℕ) (h : i < 27) : KeptR (cR i h) := by
  have hc : (cR i h : Fin (1021 + 3)).val = 993 + i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h1 | h1 | h1)
    · rw [hc] at h1; omega
    · have := congrArg Fin.val h1; rw [hc, show (iR : Fin (1021 + 3)).val = 1020 from rfl] at this
      omega
    · have := congrArg Fin.val h1; rw [hc, show (iJ : Fin (1021 + 3)).val = 1022 from rfl] at this
      omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iG : Fin (1021 + 3)).val = 1023 from rfl] at this; omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iGh : Fin (1021 + 3)).val = 1021 from rfl] at this; omega
theorem idx_cpre (r : Regs w 1021) : idx (cpre r) = 0 :=
  idx_setIdx _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))
theorem zW_win (r : Regs w 1021) (i : Fin (1021 + 3)) (h1 : 3 ≤ i.val) (h2 : i.val < 993) :
    zW r 990 i = Word.zero w := by
  simp only [zW, ldW]; rw [if_pos ⟨h1, by omega⟩]
theorem clean_cpre_zW (r : Regs w 1021) (k : ℕ) : Clean (cpre (setLx (zW r 990) k)) := by
  intro i hi
  rw [cpre, setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]
  rcases hi with h | h | h
  · rw [Function.update_of_ne (by rintro rfl; simp [iJ] at h),
      Function.update_of_ne (by rintro rfl; simp [iR] at h)]
    simp only [setLx]
    rw [Function.update_of_ne (by rintro rfl; simp [lxR, cR] at h)]
    exact zW_win r i h.1 (by omega)
  · subst h; rw [Function.update_of_ne (by decide), Function.update_self]
  · subst h; rw [Function.update_self]
theorem cpre_kept (r : Regs w 1021) (i : Fin (1021 + 3)) (h : KeptR i) : cpre r i = r i := by
  rw [cpre, setIdx_kept _ _ _ h.2.1 h.2.2, Function.update_of_ne (fun e => h.1 (Or.inr (Or.inr e))),
    Function.update_of_ne (fun e => h.1 (Or.inr (Or.inl e)))]
section run
variable (c : Circ w) (N : Machine w 1021) (O : Oracle w) (Q : Regs w 1021 → Prop)
  (hQ : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
  (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
  (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
include hQ hM hlen hk hm h2k in
theorem cphase_run (r0 rC : Regs w 1021) (mem : Mem w) (kpre : ℕ) (tpre : Trace)
    (hpre : DetExec N O r0 mem rC mem tpre kpre) (hQr : Q rC) (hCl : Clean rC) (hG : idx rC = 0)
    (f : ℕ) :
    N.run O (kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length + f)) r0 mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
        (N.run O f (setIdx rC c.length) (OblivCircuit.Circuit.run c t mem)).map
          (Machine.appendOut (tpre ++ circTrace c)) := by
  rw [run_det hpre, circuit_run c N O Q hQ hM hlen hk hm h2k c.length 0 rC mem c (by omega)
    List.drop_zero hQr hCl hG f, PMF.map_bind]
  congr 1; funext t
  rw [PMF.map_comp, ← appendOut_appendOut]
  rfl
end run
end Headline.CPhase
end
section
set_option autoImplicit false
namespace Headline.Seg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat
variable {w : ℕ}
theorem run_leS_mono {K : ℕ} (M : Machine w K) (O : Oracle w) :
    ∀ (f f' : ℕ) (r : Regs w K) (m : Mem w), f ≤ f' → LeS (M.run O f r m) (M.run O f' r m) := by
  intro f
  induction f with
  | zero => intro f' r m _; exact leS_none _
  | succ f ih =>
    intro f' r m hf
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => simp only [Machine.run, hs]; exact leS_refl _
    | read a nx => simp only [Machine.run, hs]; exact leS_map _ _ (ih _ _ _ hfg) _
    | write a v nx => simp only [Machine.run, hs]; exact leS_map _ _ (ih _ _ _ hfg) _
    | sample m' hm nx => simp only [Machine.run, hs]; exact leS_bind _ _ _ fun i => ih _ _ _ hfg
    | query x nx => simp only [Machine.run, hs]; exact ih _ _ _ hfg
section ops
variable {N : Machine w 1021} {O : Oracle w} {P Q R : Regs w 1021 → Prop}
theorem PhS.comp_k (s1 : PhS N O P Q) (s2 : PhS N O Q R) : (s1.comp s2).k = s1.k + s2.k := rfl
theorem PhS.chain_k (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) :
    ∀ n, (PhS.chain I s n).k = ∑ j ∈ Finset.range n, (s j).k
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, ← PhS.chain_k I s n]; rfl
end ops
section circ
open PerfORAM.EmbedR
noncomputable def PhS.circ (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop)
    (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length)) : PhS N O P Q where
  W G r m := (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
    (G (setIdx (d r m).1 c.length) (OblivCircuit.Circuit.run c t m)).map
      (Machine.appendOut ((d r m).2 ++ circTrace c))
  k := kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length)
  mono G G' h r m hp := leS_bind _ _ _ fun t => leS_map _ _ (h _ _ (hQ r m hp)) _
  dom F r m hp := by
    rw [Nat.add_assoc, CPhase.cphase_run c N O Qc hQc hM hlen hk hm h2k r (d r m).1 m kpre
      (d r m).2 (hd r m hp) (hdQ r m hp).1 (hdQ r m hp).2.1 (hdQ r m hp).2.2 F]
    exact leS_refl _
end circ
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
noncomputable def lpWG (G : Cont w) : ℕ → ℕ → Cont w
  | 0, _, r, mem => G r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpWG G k (j + 1)) (g j) j r' m') (q j) r mem)
theorem lpW_eq (F : ℕ) : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w),
    lpW N O fP MP base Sp C NP hNP q g F k j r mem =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k j r mem := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro j r mem
    simp only [lpW, lpWG]
    rw [show lpW N O fP MP base Sp C NP hNP q g F k (j + 1) =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k (j + 1) from
        funext fun r => funext fun m => ih (j + 1) r m]
theorem lfuel_add (F : ℕ) : ∀ (k j : ℕ), lfuel fP q F k j = lfuel fP q 0 k j + F := by
  intro k
  induction k with
  | zero => intro j; simp [lfuel]
  | succ k ih =>
    intro j
    simp only [lfuel]
    rw [dfuel_add fP (1 + lfuel fP q F k (j + 1)), dfuel_add fP (1 + lfuel fP q 0 k (j + 1)), ih]
    omega
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
def LoopEnd (r : Regs w 1021) : Prop := InP r ∧ lxOf r = n ∧ pcOf r = 0 ∧ mdOf r = 0
include hInP hInX hlen hn in
theorem lpWG_mono (G G' : Cont w) (hG : ∀ r m, LoopEnd n InP r → LeS (G r m) (G' r m)) :
    ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j → pcOf r = 0 →
      mdOf r = 0 → LeS (lpWG O fP MP base Sp C NP hNP q g G k j r mem)
        (lpWG O fP MP base Sp C NP hNP q g G' k j r mem) := by
  intro k
  induction k with
  | zero => intro j r mem hj h1 h2 h3 h4; exact hG r mem ⟨h1, by rw [h2]; omega, h3, h4⟩
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    simp only [lpWG]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
variable (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hst hgl hw hC hI in
noncomputable def PhS.loop : PhS N O (fun r => InP r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0)
    (LoopEnd n InP) where
  W G r m := lpWG O fP MP base Sp C NP hNP q g G n 0 r m
  k := lfuel fP q 0 n 0
  mono G G' h r m hp := lpWG_mono O fP MP base Sp C NP hNP q g n InP hInP hInX hlen hn G G' h n 0 r m
    (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  dom F r m hp := by
    rw [← lpW_eq N O fP MP base Sp C NP hNP q g F, ← lfuel_add]
    exact loop_ge N O fP MP base Sp C NP hNP q g F n InP hInP hInX hst hgl hw hlen hn hC hI n 0 r m
      (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
end loop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccWG (c : GCallS w 990) (sb : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (G : Cont w)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (G (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
theorem ccW_eq (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (rL : Regs w 1021)
    (mem : Mem w) (f : ℕ) : ccW N O c sb F nxt2 rL mem f = ccWG O c sb nxt2 (N.run O F) rL mem f :=
  rfl
variable (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
include hsel hdep hC hw hx hL hselL hret hS hQ in
noncomputable def PhS.ccall : PhS N O Pc Qc where
  W G r m := ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f
  k := 991 + (f + 1 + 991)
  mono G G' h r m hp := by
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨ri, mi, ti⟩
    · exact leS_refl _
    · simp only
      split_ifs
      · exact leS_map _ _ (h _ _ (hQ r m hp ri ti.length)) _
      · exact leS_refl _
  dom F r m hp := by
    have h := ccall_ge N sel hsel hdep O c hC hw sb F f nxt nxt2 r m (hL r m hp) (hselL r m hp) hret
      (hS r m hp)
    rw [setLx_self r (hx r hp), ccW_eq] at h
    rw [show 991 + (f + 1 + 991) + F = 991 + (f + 1 + (991 + F)) by omega]
    exact h
end comb
end Headline.Seg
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
theorem disp_refl (r : Regs w 1021) : Disp r r := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem disp_setPc (r : Regs w 1021) (i : ℕ) : Disp (setPc r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_setMd (r : Regs w 1021) (i : ℕ) : Disp (setMd r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_saveG (r : Regs w 1021) : Disp (saveG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_restoreG (r : Regs w 1021) : Disp (restoreG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_setDS (r : Regs w 1021) (s : DS w) : Disp (setDS r s) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => setDS_out r s i (Or.inr (by omega))
theorem disp_fdan (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r fdR x) anR y) r :=
  disp_trans (disp_upd (Function.update r fdR x) anR y (by decide) (by decide) (by decide) (by decide)
    (by decide)) (disp_upd r fdR x (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_ansL (r : Regs w 1021) : Disp (ansL r) r := by
  unfold ansL
  split_ifs
  · exact disp_refl r
  · exact disp_fdan r _ _
  · exact disp_fdan r _ _
  · exact disp_refl r
theorem disp_of_stab {r r' : Regs w 1021} (h : Stab r r') : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem ctr_set (r : Regs w 1021) {x : ℕ} (hx : x < 2 ^ w * 2 ^ w) : ctrOf (setCtr r x) = x := by
  unfold ctrOf setCtr
  rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem dead_setCtr (r : Regs w 1021) (x : ℕ) : IsDead (setCtr r x) ↔ IsDead r := by
  simp only [IsDead, setCtr]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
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
theorem disp_u3 (r : Regs w 1021) (x y z : Word w) :
    Disp (Function.update (Function.update (Function.update r opR x) adR y) daR z) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u5 (r : Regs w 1021) (x1 x2 x3 x4 x5 : Word w) :
    Disp (Function.update (Function.update (Function.update (Function.update (Function.update r rhR x1)
      rtR x2) rvR x3) fdR x4) anR x5) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u01 (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r 0 x) 1 y) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
def InD (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def P2 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 2 ∧ lxOf r = 0 ∧ lvOf r = 0 ∧ Ok c r
def I3 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 3 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P4 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 4 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P7 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 7 ∧ lxOf r = 0 ∧ Ok c r
def P9 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 9 ∧ Ok c r
def P11 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 11 ∧ Ok c r
theorem inD_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InD k c r') : InD k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
noncomputable def sel (a : APar w) (r : Regs w 1021) : Option (GCallS w 990) :=
  if phOf r = 5 ∧ ¬ IsDead r then some (cLev a (ctrOf r) (lvOf r)) else none
theorem sel_spec (a : APar w) (r : Regs w 1021) (cc : GCallS w 990) (h : sel a r = some cc) :
    (oramM a).step r = gcallOp hC9 cc r := by
  unfold sel at h
  split_ifs at h with hh
  cases h
  exact step_5 a r hh.2 hh.1
theorem sel_dep (a : APar w) (r r' : Regs w 1021) (h : HiEqG 990 r r') : sel a r = sel a r' := by
  have d := disp_of_hiEqG h
  simp only [sel, d.ph, d.ctr, d.lv, d.dead]
section seg
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem one_le_w : 1 ≤ w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; norm_num at hw
  · exact h
include hw in
theorem entU_props (c : ℕ) (r : Regs w 1021) (hp : P0 c r) :
    InD 1 c (entU r) ∧ pcOf (entU r) = 0 ∧ mdOf (entU r) = 0 := by
  have hX := disp_trans (disp_setDS (Function.update (Function.update (Function.update r opR (r 0))
    adR (r 1)) daR (r 2)) { getDS r with key := (r 1).val }) (disp_u3 r (r 0) (r 1) (r 2))
  set X := setDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR (r 2))
    { getDS r with key := (r 1).val }
  have hD := disp_trans (disp_setPc (setMd (setPh X 1) 0) 0) (disp_setMd (setPh X 1) 0)
  have e : entU r = setPc (setMd (setPh X 1) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX hp.2.2))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
noncomputable def sEnt (c : ℕ) : PhS (oramM a) O (P0 c) (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.skip _ O _ _ entU (fun r hp => step_0 a r hp.2.2.1 hp.1 hp.2.1) (entU_props hw c)
noncomputable def sLk (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s) :
    PhS (oramM a) O (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pL c) (InD 1 c) (inD_stab 1 c)
    (fun r h hp => by
      have e := step_1 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlL hCP hIL
include hw in
theorem lkU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : P2 c (lkU r) := by
  simp only [lkU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, lv_set _ (by omega)]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_u5 r _ _ _ _ _) h)))
noncomputable def sLkG (c : ℕ) : PhS (oramM a) O
    (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) (P2 c) :=
  PhS.skip _ O _ _ lkU (fun r h => step_1g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => lkU_props hw c r h.1.2)
include hw in
theorem spU_props (c : ℕ) (r : Regs w 1021) (h : P2 c r) : I3 c 0 (spU (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  refine ⟨ph_set _ (by omega), by simp only [spU]; rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · simp only [spU]; rw [lv_setPh, hD.lv, h.2.2.1]
  · exact ok_setPh _ _ (ok_of_disp hD h.2.2.2)
include hw in
theorem sp_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P2 c r) :
    DetExec (oramM a) O r m (spU (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM a) O a.sbP spU hw r m (fun i _ => step_2 a _
    (fun hd => hp.2.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sSp (c : ℕ) : PhS (oramM a) O (P2 c) (I3 c 0) :=
  PhS.det _ O _ _ 991 (fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact sp_det a O hw c r m hp) (fun r _ hp => spU_props hw c r hp)
include hw in
theorem riU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) :
    InD 8 c (riU r) ∧ pcOf (riU r) = 0 ∧ mdOf (riU r) = 0 := by
  set X := setDS (restoreG r) { getDS r with ne := neOf r }
  have hX := disp_trans (disp_setDS (restoreG r) { getDS r with ne := neOf r }) (disp_restoreG r)
  have hD := disp_trans (disp_setPc (setMd (setPh X 8) 0) 0) (disp_setMd (setPh X 8) 0)
  have e : riU r = setPc (setMd (setPh X 8) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX h))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
include hw in
theorem rl_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P7 c r) :
    DetExec (oramM a) O r m (riU (setLx (ldW a.sbP r m 990) 990)) m (ldTr a.sbP 990) 991 := by
  have h := det_ld (oramM a) O a.sbP riU hw r m (fun i hi => by
    have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
    exact step_7 a _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sRl (c : ℕ) : PhS (oramM a) O (P7 c)
    (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.det _ O _ _ 991 (fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by dsimp only; exact rl_det a O hw c r m hp)
    (fun r m hp => riU_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990)
      (disp_ldW a.sbP r m le_rfl)) hp.2.2))
noncomputable def sIn (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PhS (oramM a) O (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pI c) (InD 8 c) (inD_stab 8 c)
    (fun r h hp => by
      have e := step_8 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlI hCP hII
include hw in
theorem finU_props (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) (r : Regs w 1021) (h : Ok c r) :
    P9 (c + 1) (finU r) := by
  refine ⟨ph_set _ (by omega), fun hd => h.1 ((dead_setCtr r _).1 ((dead_setPh _ _).1 hd)), ?_⟩
  simp only [finU]; rw [ctr_setPh, ctr_set _ (by rw [h.2]; exact hc), h.2]
noncomputable def sFin (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) : PhS (oramM a) O
    (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) (P9 (c + 1)) :=
  PhS.skip _ O _ _ finU (fun r h => step_8g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => finU_props hw c hc r h.1.2)
end seg
section lev
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem ldU_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) :
    phOf (ldU x) = 5 ∧ lvOf (ldU x) = lvOf x ∧ Ok c (ldU x) := by
  have hG := disp_setG (setPh (setIn x (cmdOf x)) 5) 0
  have e : ldU x = setG (setPh (setIn x (cmdOf x)) 5) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), hG.lv.trans ((lv_setPh _ _).trans (disp_setIn x _).lv),
    ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem post_props (c j : ℕ) (rL : Regs w 1021) (ri : Regs w 990) (k i : ℕ) (h : Ok c rL) :
    phOf (setLx (gpost (cLev a c j) rL ri k) i) = 6 ∧
      lvOf (setLx (gpost (cLev a c j) rL ri k) i) = lvOf rL ∧
      Ok c (setLx (gpost (cLev a c j) rL ri k) i) := by
  have e : setLx (gpost (cLev a c j) rL ri k) i =
      setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i := rfl
  rw [e]
  have hD := disp_trans (disp_setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i)
    (disp_setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0)
  have hE := disp_trans (disp_setG (ext rL ri) (gcnt rL + k)) (disp_ext (le_refl 990) rL ri)
  exact ⟨hD.ph.trans (ph_set _ (by omega)), hD.lv.trans ((lv_setPh _ _).trans hE.lv),
    ok_of_disp hD (ok_setPh _ _ (ok_of_disp hE h))⟩
theorem call_hL (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (i : ℕ) (hi : i ≤ 990) :
    (oramM a).step (setLx (ldW (a.csb j) r mem i) i) =
      ldOp (a.csb j) ldU (setLx (ldW (a.csb j) r mem i) i) := by
  have hD := disp_trans (disp_setLx (ldW (a.csb j) r mem i) i) (disp_ldW (a.csb j) r mem hi)
  rw [step_4 a _ (fun hd => h.2.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1), hD.lv, h.2.2.1]
include hw in
theorem call_sel (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) :
    sel a (ldU (setLx (ldW (a.csb j) r mem 990) 990)) = some (cLev a c j) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨h5, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  simp only [sel]; rw [if_pos ⟨h5, hok.1⟩, hok.2, hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hS (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (ri : Regs w 990)
    (k i : ℕ) (_hi : i ≤ 990) :
    (oramM a).step (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) =
      svOp (a.csb j) svU
        (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨h6, hlv', hok'⟩ := post_props a hw c j _ ri k i hok
  rw [step_6 a _ hok'.1 h6, hlv', hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hQ (c j : ℕ) (hj : j + 1 < 2 ^ w) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r)
    (ri : Regs w 990) (k : ℕ) :
    I3 c (j + 1)
      (svU (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990)) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨_, hlv', hok'⟩ := post_props a hw c j _ ri k 990 hok
  set s := setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990
  have hs : lvOf s = j := by rw [hlv', hlv, hD.lv, h.2.2.1]
  simp only [svU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, hs, lv_set _ hj]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_ansL s) hok')))
noncomputable def sCall (fC : ℕ → ℕ) (c j : ℕ) (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w) :
    PhS (oramM a) O (P4 c j) (I3 c (j + 1)) :=
  PhS.ccall (oramM a) (sel a) (sel_spec a) (sel_dep a) O (P4 c j) (I3 c (j + 1)) (cLev a c j) hC hw
    (a.csb j) (fC j) ldU svU (fun _ h => h.2.1) (call_hL a c j) (call_sel a hw c j)
    (fun r => by simp only [cLev, setLx, Function.update_self]) (call_hS a hw c j)
    (call_hQ a hw c j hj)
noncomputable def sGo (c j : ℕ) (hj : j < a.L) (hf : a.full c j = true) :
    PhS (oramM a) O (I3 c j) (P4 c j) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setPh r 4 := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hf]
    rw [e]
    exact ⟨ph_set _ (by omega), by rw [lx_setPh, h.2.1], by rw [lv_setPh, h.2.2.1],
      ok_setPh _ _ h.2.2.2⟩)
noncomputable def sEmp (c j : ℕ) (hj : j < a.L) (hf : a.full c j = false) (hj' : j + 1 < 2 ^ w) :
    PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLv r (j + 1) := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hf])]
    rw [e]
    exact ⟨by rw [ph_setLv, h.1], by rw [lx_setLv, h.2.1], lv_set _ hj', ok_setLv _ _ h.2.2.2⟩)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
noncomputable def sLev (c j : ℕ) : PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  if hj : j < a.L then
    (if hf : a.full c j = true then (sGo a O hw c j hj hf).comp
      (sCall a O hw fC c j (hcC j hj) (by omega))
    else sEmp a O c j hj (by simpa using hf) (by omega))
  else PhS.bot _ O _ _
noncomputable def sEnd (c : ℕ) : PhS (oramM a) O (I3 c a.L) (P7 c) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLx (setPh r 7) 0 := by
      simp only [lvU]; rw [if_neg (by rw [h.2.2.1]; omega)]
    rw [e]
    exact ⟨(disp_setLx _ 0).ph.trans (ph_set _ (by omega)), lx_setLx' _,
      ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h.2.2.2)⟩)
noncomputable def sLoop (c : ℕ) : PhS (oramM a) O (I3 c 0) (P7 c) :=
  (PhS.chain (I3 c) (sLev a O hw fC hLw hcC c) a.L).comp (sEnd a O hw c)
theorem sLev_k (c j : ℕ) : (sLev a O hw fC hLw hcC c j).k =
    if j < a.L then (if a.full c j = true then 1 + (991 + (fC j + 1 + 991)) else 1) else 0 := by
  unfold sLev
  split_ifs <;> rfl
end lev
section acc
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
noncomputable def accS : PhS (oramM a) O (P0 c) (P9 (c + 1)) :=
  (sEnt a O hw c).comp ((sLk a O hw fP c hCP hlL hIL).comp ((sLkG a O hw c).comp
    ((sSp a O hw c).comp ((sLoop a O hw fC hLw hcC c).comp ((sRl a O hw c).comp
      ((sIn a O hw fP c hCP hlI hII).comp (sFin a O hw c hc)))))))
theorem accS_k : (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).k =
    1 + dfuel 0 fP (a.pL c) + 1 + 991 +
      ((∑ j ∈ Finset.range a.L,
        (if a.full c j = true then 1 + (991 + (fC j + 1 + 991)) else 1)) + 1) +
      991 + dfuel 0 fP (a.pI c) + 1 := by
  have h := PhS.chain_k (I3 c) (sLev a O hw fC hLw hcC c) a.L
  have h2 : ∑ j ∈ Finset.range a.L, (sLev a O hw fC hLw hcC c j).k =
      ∑ j ∈ Finset.range a.L, (if a.full c j = true then 1 + (991 + (fC j + 1 + 991)) else 1) :=
    Finset.sum_congr rfl fun j hj => by
      rw [sLev_k, if_pos (Finset.mem_range.1 hj)]
  simp only [accS, PhS.comp_k, sLoop, h, h2, sEnt, sLk, sLkG, sSp, sEnd, sRl, sIn, sFin, PhS.skip,
    PhS.det, PhS.dop]
  omega
end acc
section fin
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sNo (c : ℕ) (hdue : a.due c = false) : PhS (oramM a) O (P9 c) (P11 c) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 11 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
noncomputable def sReb (c : ℕ) (hdue : a.due c = true) :
    PhS (oramM a) O (P9 c) (fun r => phOf r = 10 ∧ Ok c r) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 10 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
include hw in
theorem ansU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : Halted c (ansU r) := by
  have hD := disp_u01 r (r anR) (Word.ofNat w (2 ^ w - 1))
  refine ⟨ph_set _ (by omega), ?_, ok_setPh _ _ (ok_of_disp hD h)⟩
  have e : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
    simp only [ansU, setPh]
    rw [Function.update_of_ne (by decide), Function.update_self]
  rw [e]; exact ofNat_val (by have := Nat.two_pow_pos w; omega)
noncomputable def sAns (c : ℕ) : PhS (oramM a) O (P11 c) (Halted c) :=
  PhS.skip _ O _ _ ansU (fun r h => step_11 a r h.2.1 h.1) (fun r h => ansU_props hw c r h.2)
end fin
section whole
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
noncomputable def accF : PhS (oramM a) O (P0 c) (Halted (c + 1)) :=
  (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).comp
    ((sNo a O hw (c + 1) hdue).comp (sAns a O hw (c + 1)))
theorem accF_k : (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue).k =
    (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).k + 2 := rfl
end whole
theorem p0_init (x : Fin 3 → Word w) (hx : (x 1).val ≠ 2 ^ w - 1) :
    P0 0 (setIn (fun _ => Word.zero w) x) := by
  refine ⟨?_, by simpa [setIn] using hx, ?_, ?_⟩
  · simp [phOf, setIn, CCall.phR, cR, Word.zero]
  · simp [IsDead, setIn, deadR, cR, Word.zero]
  · simp [ctrOf, setIn, ctHi, ctLo, cR, Word.zero]
theorem p0_next (c : ℕ) (r : Regs w 1021) (h : Halted c r) (x : Fin 3 → Word w)
    (hx : (x 1).val ≠ 2 ^ w - 1) : P0 c (setIn r x) := by
  have hD := disp_setIn r x
  exact ⟨hD.ph.trans h.1, by simpa [setIn] using hx, ok_of_disp hD h.2.2⟩
theorem addr_ne_marker {N : ℕ} (hN : N ≤ 2 ^ w - 1) (q : Req w N) : (q.encode 1).val ≠ 2 ^ w - 1 := by
  simp only [Req.encode, Matrix.cons_val_one, Matrix.cons_val_zero, Word.ofNat]
  have h1 := q.addr.isLt
  have : q.addr.val % 2 ^ w = q.addr.val := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Frame
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access
variable {w : ℕ}
section mid
theorem lkU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 993) : lkU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 993 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne lxR (by decide)
  have e3 := hne lvR (by decide)
  have e4 := hne rhR (by decide)
  have e5 := hne rtR (by decide)
  have e6 := hne rvR (by decide)
  have e7 := hne fdR (by decide)
  have e8 := hne anR (by decide)
  simp only [lkU, setPh, setLx, setLv, Function.update_apply, e1, e2, e3, e4, e5, e6, e7, e8, if_false]
theorem riU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : riU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 963 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne pcR (by decide)
  have e3 := hne mdR (by decide)
  have e4 := hne gLo (by decide)
  have e5 := hne gHi (by decide)
  simp only [riU, setPh, setPc, setMd, Function.update_apply, e1, e2, e3, if_false]
  rw [setDS_out _ _ i (Or.inl hi)]
  simp only [restoreG, Function.update_apply, e4, e5, if_false]
end mid
end Headline.Frame
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hlay in
theorem mem_after_spl {rP : Regs w 960} {m mh mP : Mem w} (hm : m = ovl sbP rP (merge bP SpP mh mP))
    (X : Regs w 1021) (mi : Mem w) :
    svMem sb X (merge c.base c.Sp m mi) 990 =
      ovl sbP rP (merge bP SpP (svMem sb X (merge c.base c.Sp mh mi) 990) mP) := by
  funext x
  by_cases hs : sb ≤ x ∧ x < sb + 990
  · have := hlay x (Or.inl hs)
    simp only [svMem, ovl, merge]
    rw [if_pos hs, dif_neg (by omega), if_neg (by omega), if_pos hs]
  by_cases hc : c.base ≤ x ∧ x < c.base + c.Sp
  · have := hlay x (Or.inr hc)
    simp only [svMem, ovl, merge]
    rw [if_neg hs, if_pos hc, dif_neg (by omega), if_neg (by omega), if_neg hs, if_pos hc]
  · have e : svMem sb X (merge c.base c.Sp m mi) 990 x = m x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    have e' : svMem sb X (merge c.base c.Sp mh mi) 990 x = mh x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    rw [e, hm]
    simp only [ovl]
    split_ifs with h1
    · rfl
    · simp only [merge]; split_ifs with h2
      · rfl
      · exact e'.symm
end ccall
end Headline.PForm
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
theorem inD_hi (k c : ℕ) (n : ℕ) (r r' : Regs w 1021) (h : HiEq r r')
    (hq : InD k c r ∧ pcOf r = n ∧ mdOf r = 0) : InD k c r' ∧ pcOf r' = n ∧ mdOf r' = 0 := by
  have d := disp_hiEq h
  refine ⟨⟨d.ph.symm.trans hq.1.1, fun hd => hq.1.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.1.2.2⟩, ?_, ?_⟩
  · unfold pcOf; rw [← h pcR (by decide)]; exact hq.2.1
  · unfold mdOf; rw [← h mdR (by decide)]; exact hq.2.2
theorem ldU_hi (x x' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) :
    ldU x = ldU x' := by
  have e1 : cmdOf x = cmdOf x' := by
    simp only [cmdOf, flagK, lvOf, h fdR (by decide), h rhR (by decide), h rtR (by decide),
      h lvR (by decide), h adR (by decide)]
    congr
  simp only [ldU]
  rw [e1, setIn_R0 (K := 1021) h]
end sat
section spill
open Headline.CCall
theorem jr_spill (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP) (e : ℕ)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    JR bP SpP sbP .spl (u (setLx rh 990)) (svMem sbP rh mh 990) rP mP (u (setLx r 990))
      (svMem sbP r m 990) := by
  refine ⟨hu _ _ fun i hi => ?_, funext fun x => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · exact hJ.1 i hi
  · by_cases h1 : sbP ≤ x ∧ x < sbP + 960
    · simp only [svMem, ovl]
      rw [if_pos ⟨h1.1, by omega⟩, dif_pos h1]
      have hv : (wI (x - sbP)).val = x - sbP + 3 := by rw [wI_val (by omega)]; omega
      rw [hJ.2.2.1 (wI (x - sbP)) (by rw [hv]; omega)]
      congr 1; exact Fin.ext hv
    by_cases h2 : sbP ≤ x ∧ x < sbP + 990
    · simp only [svMem, ovl, merge]
      rw [if_pos h2, dif_neg h1, if_neg (by omega), if_pos h2]
      exact hJ.1 _ (by rw [wI_val (by omega)]; omega)
    · simp only [svMem, ovl]
      rw [if_neg h2, dif_neg h1, hJ.2.2.2 x (by omega)]
      simp only [merge, svMem]
      split_ifs <;> first | rfl | omega
theorem jr_reload (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i)
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP .spl rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (u (setLx (ldW sbP rh mh 990) 990)) mh rP mP
      (u (setLx (ldW sbP r m 990) 990)) m := by
  have hm := hJ.2
  refine ⟨hu _ _ fun i hi => ?_, fun i hi _ => absurd hi (Nat.not_lt_zero _), fun i h => ?_,
    fun x hx => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · simp only [ldW]
      split_ifs with h3
      · rw [hm]; simp only [ovl, merge]
        rw [dif_neg (by omega), if_neg (by omega)]
      · exact hJ.1 i hi
  · rw [hlo _ i h.2]
    simp only [setLx, Function.update_apply]
    rw [if_neg (fun e => by subst e; revert h; decide)]
    simp only [ldW]; rw [if_pos ⟨h.1, by omega⟩, hm]
    simp only [ovl]; rw [dif_pos ⟨by omega, by omega⟩]
    congr 1; apply Fin.ext; simp only; omega
  · rw [hm]; simp only [ovl]; rw [dif_neg (by omega)]
end spill
section mid
open Headline.Access Headline.CCall
theorem lvU_hu (a : APar w) (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lvU a r) (lvU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [lvU, d.lv, d.ctr]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx, Function.update_apply] <;>
    split_ifs <;> first | rfl | exact h i hi
theorem lvU_lo (a : APar w) (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : lvU a r i = r i := by
  simp only [lvU]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx] <;>
    simp only [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i lvR hi (by decide)),
      Function.update_of_ne (ne_hi i lxR hi (by decide))]
theorem lkU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lkU r) (lkU r') := by
  intro i hi
  simp only [lkU, CCall.setPh, setLx, setLv, Function.update_apply, getDS_hi h]
  split_ifs <;> first | rfl | exact h i hi
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem qi_I3 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (I3 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P4 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (P4 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P7 (md : Md) : QI a.baseP a.SpP a.sbP md (P7 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e5 c hq.2.2⟩
theorem qi_P2 (md : Md) : QI a.baseP a.SpP a.sbP md (P2 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem entU_hu (r r' : Regs w 1021) (h : HiEq r r') (hl : ∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) :
    HiEq (entU r) (entU r') := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  intro i hi
  simp only [entU, setPc, setMd, setPh, Function.update_apply, e0, e1, e2, getDS_hi h]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, Function.update_apply]
    split_ifs <;> first | rfl | exact h i hi
theorem entU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : entU r i = r i := by
  simp only [entU, setPc, setMd, setPh]
  rw [Function.update_of_ne (ne_hi i pcR hi (by decide)), Function.update_of_ne (ne_hi i mdR hi (by decide)),
    Function.update_of_ne (ne_hi i phR hi (by decide)), setDS_out _ _ i (Or.inl hi),
    Function.update_of_ne (ne_hi i daR hi (by decide)), Function.update_of_ne (ne_hi i adR hi (by decide)),
    Function.update_of_ne (ne_hi i opR hi (by decide))]
theorem finU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (finU r) (finU r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [finU, setPh, setCtr, Function.update_apply, d.ctr]
  split_ifs <;> first | rfl | exact h i hi
theorem finU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : finU r i = r i := by
  simp only [finU, setPh, setCtr]
  rw [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i ctHi hi (by decide)),
    Function.update_of_ne (ne_hi i ctLo hi (by decide))]
theorem qi_D (md : Md) (k c n : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => InD k c r ∧ pcOf r = n ∧ mdOf r = 0) :=
  qi_hi _ _ _ _ _ fun r r' h hq => inD_hi k c n r r' h hq
theorem qi_P9 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P9 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
end mid
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.RSeg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall Headline.BCall Headline.Seg
variable {w : ℕ}
section inst
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
  (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (hx : ∀ r, P r → lxOf r = 0)
include hsel hdep hC hw hx in
noncomputable def PhS.bcall
    (hZ : ∀ r, P r → ∀ i ≤ 990, N.step (setLx (zW r i) i) = zOp nxt (setLx (zW r i) i))
    (hselL : ∀ r, P r → sel (nxt (setLx (zW r 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i))
    (hQ : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ),
      Q (nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 990))) : PhS N O P Q :=
  PhS.pcall N sel hsel hdep O P Q c hC 991 991 f (fun r m => (nxt (setLx (zW r 990) 990), m, []))
    (fun r m hp => by
      dsimp only
      have h := det_z N O nxt hw r m (hZ r hp)
      rw [setLx_self r (hx r hp)] at h
      exact h)
    (fun r _ hp => hselL r hp) (fun r m => (nxt2 (setLx r 990), svMem sb r m 990, svTr sb 990))
    (fun r m hp ri k m' => by
      dsimp only
      have h0 : setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 0 =
          gpost c (nxt (setLx (zW r 990) 990)) ri k := by
        simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
      have hd := det_sv N O sb nxt2 hw (gpost c (nxt (setLx (zW r 990) 990)) ri k) m' (hS r hp ri k)
      rw [h0] at hd
      exact hd)
    (fun r _ hp ri k _ => hQ r hp ri k)
end inst
end Headline.RSeg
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
theorem lx_setMd (r : Regs w 1021) (k : ℕ) : lxOf (setMd r k) = lxOf r := by
  simp only [lxOf, setMd]; rw [Function.update_of_ne (by decide)]
theorem lx_setPc (r : Regs w 1021) (k : ℕ) : lxOf (setPc r k) = lxOf r := by
  simp only [lxOf, setPc]; rw [Function.update_of_ne (by decide)]
theorem disp_zW (r : Regs w 1021) {k : ℕ} (hk : k ≤ 990) : Disp (zW r k) r := disp_ldW 0 r _ hk
theorem disp_kept (r r' : Regs w 1021) (h : ∀ i, PerfORAM.EmbedR.KeptR i → r i = r' i) : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact h _ (CPhase.kept_cR 2 (by norm_num))
    · exact h _ (CPhase.kept_cR 4 (by norm_num))
    · exact h _ (CPhase.kept_cR 5 (by norm_num))
    · exact h _ (CPhase.kept_cR 6 (by norm_num))
    · exact h _ (CPhase.kept_cR 26 (by norm_num))
theorem disp_cpre (r : Regs w 1021) : Disp (CPhase.cpre r) r :=
  disp_kept _ _ fun i hi => CPhase.cpre_kept r i hi
theorem disp_setIdx (r : Regs w 1021) (n : ℕ) : Disp (PerfORAM.EmbedR.setIdx r n) r :=
  disp_kept _ _ fun _ hi => PerfORAM.EmbedR.setIdx_kept _ _ _ hi.2.1 hi.2.2
def R10 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 10 ∧ Ok c r
def InL (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def L0 (k c : ℕ) (r : Regs w 1021) : Prop := InL k c r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0
def CE (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) (r : Regs w 1021) : Prop :=
  phOf r = k ∧ Ok c r ∧ (PerfORAM.EmbedR.gateAt cc (PerfORAM.EmbedR.idx r)).isSome = false
theorem inL_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InL k c r') : InL k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
theorem inL_setLx (k c : ℕ) (r : Regs w 1021) (i : ℕ) (h : InL k c r) : InL k c (setLx r i) :=
  ⟨(disp_setLx r i).ph.trans h.1, ok_of_disp (disp_setLx r i) h.2⟩
section gen
variable (N : Machine w 1021) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
noncomputable def sCirc (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : PhS N O (Z k c) (CE (k + 1) (cf c) c) :=
  PhS.circ N O (Z k c) (CE (k + 1) (cf c) c) (cf c) (InL (k + 1) c)
    (fun r r' hk' h => ⟨(disp_kept r' r hk').ph.trans h.1, ok_of_disp (disp_kept r' r hk') h.2⟩)
    (fun r h hg => by
      have e := hcs r h.2.1 h.1 (by rw [h.2.2]; exact Option.isSome_iff_ne_none.mpr hg)
      rw [h.2.2] at e; exact e)
    hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2 991
    (fun r _ => (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1), []))
    (fun r m hp => by
      have h := det_z N O (fun r => setPh (CPhase.cpre r) (k + 1)) hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
        exact hz _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => by
      have hD := disp_trans (disp_cpre _) (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))
      refine ⟨⟨ph_set _ hk, ok_setPh _ _ (ok_of_disp hD hp.2.2)⟩, fun i hi => ?_, ?_⟩
      · simp only [setPh]
        rw [Function.update_of_ne (fun e => (CPhase.kept_cR 2 (by norm_num)).1 (e ▸ hi))]
        exact CPhase.clean_cpre_zW r 990 i hi
      · have e1 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iG =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iG := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        have e2 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iGh =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iGh := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        simp only [PerfORAM.EmbedR.idx]; rw [e1, e2]; exact CPhase.idx_cpre _)
    (fun r m hp => by
      dsimp only
      have hD' := disp_setIdx (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1)) (cf c).length
      refine ⟨hD'.ph.trans (ph_set _ hk), ?_, ?_⟩
      · exact ok_of_disp hD' (ok_setPh _ _ (ok_of_disp (disp_trans (disp_cpre _)
          (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))) hp.2.2))
      · rw [PerfORAM.EmbedR.idx_setIdx _ _ hcc.1]
        simp [PerfORAM.EmbedR.gateAt])
noncomputable def sCEnd (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : PhS N O (CE k (cf c) c) Q :=
  PhS.skip N O _ Q nx (fun r h => by
    rw [hs r h.2.1.1 h.1, h.2.1.2]; simp only [cOp]; rw [if_neg (by rw [h.2.2]; simp)])
    (fun r h => hQ r h.1 h.2.1)
end gen
section seg
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem r10U_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 12 c (r10U r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (setPh r 12) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (setPh r 12) 0) 0) (disp_setLx (setPh r 12) 0))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [r10U]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [r10U]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [r10U]; rw [md_setMd _ (by omega)]
noncomputable def sEntR (c : ℕ) : PhS (oramM (withR a p)) O (R10 c) (L0 12 c) :=
  PhS.skip _ O _ _ r10U (fun r h => step_10 a p r h.2.1 h.1) (fun r h => r10U_props hw c r h.2)
noncomputable def sXl (fP c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 12 c) (LoopEnd p.nX (InL 12 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0) (gX p.xout)
    p.nX (InL 12 c) (inL_stab 12 c) (inL_setLx 12 c)
    (fun j _ => by
      simp only [qX, List.length_singleton]; exact Nat.one_lt_two_pow (by have := one_le_w hw; omega))
    hnX
    (fun j r hj h1 h2 h3 => by
      have e := step_12d a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_12g a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCX (fun j _ s h => allSt_qX p.xa0 j s h)
noncomputable def sXe (c : ℕ) : PhS (oramM (withR a p)) O (LoopEnd p.nX (InL 12 c)) (Z 13 c) :=
  PhS.skip _ O _ _ (fun r => setLx (setPh r 13) 0)
    (fun r h => step_12e a p r h.1.2.1 h.1.1 (by rw [h.2.1]; omega))
    (fun r h => z_of (by omega) r h.1.2)
include hw in
theorem spR_props (c : ℕ) (r : Regs w 1021) (h : Z 13 c r) : Z 14 c (spR (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  exact ⟨ph_set _ (by omega), by simp only [spR]; rw [lx_setPh, lx_setLx'],
    ok_setPh _ _ (ok_of_disp hD h.2.2)⟩
include hw in
theorem spR_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : Z 13 c r) :
    DetExec (oramM (withR a p)) O r m (spR (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM (withR a p)) O a.sbP spR hw r m (fun i _ => step_13 a p _
    (fun hd => hp.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  rw [setLx_self r hp.2.1] at h
  exact h
noncomputable def sSpR (c : ℕ) : PhS (oramM (withR a p)) O (Z 13 c) (Z 14 c) :=
  PhS.det _ O _ _ 991 (fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact spR_det a p O hw c r m hp) (fun r _ hp => spR_props hw c r hp)
noncomputable def sCA (c : ℕ) (hcc : COk (p.cA c)) :
    PhS (oramM (withR a p)) O (Z 14 c) (CE 15 (p.cA c) c) :=
  sCirc _ O hw 14 (by omega) p.cA c (fun r hd h => step_14 a p r hd h)
    (fun r hd h hg => by rw [step_15 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
include hw in
theorem i16_0 (c : ℕ) (r : Regs w 1021) (h : Ok c r) : I16 c 0 (setLv (setLx (setPh r 16) 0) 0) :=
  ⟨by rw [ph_setLv, (disp_setLx _ 0).ph, ph_set _ (by omega)], by rw [lx_setLv, lx_setLx'],
    lv_set _ (by have := Nat.two_pow_pos w; omega),
    ok_setLv _ _ (ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h))⟩
noncomputable def sCAe (c : ℕ) : PhS (oramM (withR a p)) O (CE 15 (p.cA c) c) (I16 c 0) :=
  sCEnd _ O 15 p.cA c (fun r => setLv (setLx (setPh r 16) 0) 0) (I16 c 0)
    (fun r hd h => step_15 a p r hd h) (fun r _ h => i16_0 hw c r h)
variable (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem sLevX_k (c j : ℕ) : (sLevX a p O hw fE hLw hcCE c j).k =
    if j < a.L then (if p.xl c j = true then 1 + (991 + (fE j + 1 + 0)) else 1) else 0 := by
  unfold sLevX
  split_ifs <;> rfl
end seg
section bld
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sCB (c : ℕ) (hcc : COk (p.cB c)) :
    PhS (oramM (withR a p)) O (Z 19 c) (CE 20 (p.cB c) c) :=
  sCirc _ O hw 19 (by omega) p.cB c (fun r hd h => step_19 a p r hd h)
    (fun r hd h hg => by rw [step_20 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCBe (c : ℕ) : PhS (oramM (withR a p)) O (CE 20 (p.cB c) c) (Z 21 c) :=
  sCEnd _ O 20 p.cB c (fun r => setLx (setPh r 21) 0) (Z 21 c)
    (fun r hd h => step_20 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bnx_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) : phOf (bnx x) = 22 ∧ Ok c (bnx x) := by
  have hG := disp_setG (setPh (setIn x OblivHT.buildCmd) 22) 0
  have e : bnx x = setG (setPh (setIn x OblivHT.buildCmd) 22) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem bld_post (c : ℕ) (r : Regs w 1021) (h : Z 21 c r) (ri : Regs w 990) (k i : ℕ) :
    phOf (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) = 23 ∧
      Ok c (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) := by
  have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
  obtain ⟨_, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
  set X := bnx (setLx (zW r 990) 990)
  set Y := setG (ext X ri) (gcnt X + k)
  have hY : Disp Y X := disp_trans (disp_setG _ _) (disp_ext (le_refl 990) X ri)
  have e : gpost (cBld a p c) X ri k = setLx (setPh Y 23) 0 := rfl
  rw [e]
  have hE := disp_trans (disp_setLx (setLx (setPh Y 23) 0) i) (disp_setLx (setPh Y 23) 0)
  exact ⟨hE.ph.trans (ph_set _ (by omega)), ok_of_disp hE (ok_setPh _ _ (ok_of_disp hY hok))⟩
noncomputable def sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (Z 21 c) (Z 24 c) :=
  PhS.bcall (oramM (withR a p)) (selR a p) (selR_spec a p) (selR_dep a p) O (Z 21 c) (Z 24 c)
    (cBld a p c) hC hw (a.csb (p.tj c)) (fB (p.tj c)) bnx (fun r => setLx (setPh r 24) 0) (fun _ h => h.2.1)
    (fun r h i hi => by
      have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
      exact step_21 a p _ (fun hd => h.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1))
    (fun r h => by
      have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
      obtain ⟨h22, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
      simp only [selR]; rw [if_neg (by omega), if_pos ⟨hok.1, h22⟩, hok.2])
    (fun r => by simp only [cBld, setLx, Function.update_self])
    (fun r h ri k i _ => by
      obtain ⟨h23, hok⟩ := bld_post a p hw c r h ri k i
      rw [step_23 a p _ hok.1 h23, hok.2])
    (fun r h ri k => z_of (by omega) _ (bld_post a p hw c r h ri k 990).2)
noncomputable def sCC (c : ℕ) (hcc : COk (p.cC c)) :
    PhS (oramM (withR a p)) O (Z 24 c) (CE 25 (p.cC c) c) :=
  sCirc _ O hw 24 (by omega) p.cC c (fun r hd h => step_24 a p r hd h)
    (fun r hd h hg => by rw [step_25 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCCe (c : ℕ) : PhS (oramM (withR a p)) O (CE 25 (p.cC c) c) (Z 26 c) :=
  sCEnd _ O 25 p.cC c (fun r => setLx (setPh r 26) 0) (Z 26 c)
    (fun r hd h => step_25 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bI_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 27 c (bI r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (restoreG (setPh r 27)) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (restoreG (setPh r 27)) 0) 0)
      (disp_trans (disp_setLx (restoreG (setPh r 27)) 0) (disp_restoreG (setPh r 27))))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [bI]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [bI]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [bI]; rw [md_setMd _ (by omega)]
noncomputable def sZP (c : ℕ) : PhS (oramM (withR a p)) O (Z 26 c) (L0 27 c) :=
  PhS.det _ O _ _ 991 (fun r m => (bI (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by
      dsimp only
      have h := det_ld (oramM (withR a p)) O a.sbP bI hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
        exact step_26 a p _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => bI_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990) (disp_ldW a.sbP r m le_rfl))
      hp.2.2))
noncomputable def sBl (fP c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 27 c) (LoopEnd (p.nB c + 1) (InL 27 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB) (gB p.src)
    (p.nB c + 1) (InL 27 c) (inL_stab 27 c) (inL_setLx 27 c)
    (fun j _ => lt_of_le_of_lt (show (qB (w := w) p.bB j).length ≤ 1 by cases j <;> simp [qB])
      (Nat.one_lt_two_pow (by have := one_le_w hw; omega)))
    hnB
    (fun j r hj h1 h2 h3 => by
      have e := step_27d a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_27g a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCB (fun j _ s h => allSt_qB p.bB j s h)
noncomputable def sBe (c : ℕ) :
    PhS (oramM (withR a p)) O (LoopEnd (p.nB c + 1) (InL 27 c)) (P11 c) :=
  PhS.skip _ O _ _ (fun r => setPh r 11)
    (fun r h => step_27e a p r h.1.2.1 h.1.1 (by rw [h.2.1, h.1.2.2]; omega))
    (fun r h => ⟨ph_set _ (by omega), ok_setPh _ _ h.1.2⟩)
end bld
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE : ℕ → ℕ) (c : ℕ)
  (H : RHyp a p c)
noncomputable def rbS : PhS (oramM (withR a p)) O (R10 c) (P11 c) :=
  (sEntR a p O H.hw c).comp ((sXl a p O H.hw fP c H.hnX H.hCX).comp ((sXe a p O H.hw c).comp
    ((sSpR a p O H.hw c).comp ((sCA a p O H.hw c H.hA).comp ((sCAe a p O H.hw c).comp
    ((PhS.chain (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) a.L).comp ((sXEnd a p O H.hw c).comp
    ((sCB a p O H.hw c H.hB).comp ((sCBe a p O H.hw c).comp ((sBld a p O H.hw fB c H.hcCB).comp
    ((sCC a p O H.hw c H.hC).comp ((sCCe a p O H.hw c).comp ((sZP a p O H.hw c).comp
    ((sBl a p O H.hw fP c H.hnB H.hCB).comp (sBe a p O H.hw c)))))))))))))))
theorem rbS_k : (rbS a p O fP fB fE c H).k =
    1 + lfuel fP (qX (w := w) p.xa0) 0 p.nX 0 + 1 + 991 +
      (991 + (2 * OblivCircuit.Circuit.cost (p.cA c) + 2 * (p.cA c).length)) + 1 +
      (∑ j ∈ Finset.range a.L, (if p.xl c j = true then 1 + (991 + (fE j + 1 + 0)) else 1)) + 1 +
      (991 + (2 * OblivCircuit.Circuit.cost (p.cB c) + 2 * (p.cB c).length)) + 1 +
      (991 + (fB (p.tj c) + 1 + 991)) +
      (991 + (2 * OblivCircuit.Circuit.cost (p.cC c) + 2 * (p.cC c).length)) + 1 + 991 +
      lfuel fP (qB (w := w) p.bB) 0 (p.nB c + 1) 0 + 1 := by
  have h := PhS.chain_k (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) a.L
  have h2 : ∑ j ∈ Finset.range a.L, (sLevX a p O H.hw fE H.hLw H.hcCE c j).k =
      ∑ j ∈ Finset.range a.L, (if p.xl c j = true then 1 + (991 + (fE j + 1 + 0)) else 1) :=
    Finset.sum_congr rfl fun j hj => by rw [sLevX_k, if_pos (Finset.mem_range.1 hj)]
  simp only [rbS, PhS.comp_k, h, h2]
  simp only [sEntR, sXl, sXe, sSpR, sCA, sCAe, sXEnd, sCB, sCBe, sBld, sCC, sCCe,
    sZP, sBl, sBe, sCirc, sCEnd, PhS.skip, PhS.det, PhS.loop, PhS.circ, PhS.bcall, PhS.pcall]
  omega
end whole
section acc
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ) (c : ℕ)
  (H : AHyp a c)
noncomputable def accR (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  (accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII).comp
    ((sReb (withR a p) O H.hw (c + 1) hdue).comp
      ((rbS a p O fP fB fE (c + 1) Hr).comp (sAns (withR a p) O H.hw (c + 1))))
noncomputable def accX (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if hd : a.due (c + 1) = true then accR a p O fP fB fE fC c H (Hr hd) hd
  else accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII
    (by simp only [Bool.not_eq_true] at hd; exact hd)
theorem accR_k (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    (accR a p O fP fB fE fC c H Hr hdue).k =
      (accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII).k + 1 +
        (rbS a p O fP fB fE (c + 1) Hr).k + 1 := by
  change _ + (1 + (_ + 1)) = _
  omega
end acc
theorem leS_bind_opt {X Y : Type*} (μ ν : PMF (Option X)) (F G : Option X → PMF (Option Y))
    (hμ : LeS μ ν) (hF : F none = PMF.pure none) (h : ∀ x, LeS (F (some x)) (G (some x))) :
    LeS (μ.bind F) (ν.bind G) := fun y => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rcases o with _ | x
  · rw [hF, PMF.pure_apply, if_neg (by simp), mul_zero]; exact bot_le
  · exact mul_le_mul' (hμ x) (h x y)
def Start (c : ℕ) (r : Regs w 1021) : Prop :=
  ∀ x : Fin 3 → Word w, (x 1).val ≠ 2 ^ w - 1 → P0 c (setIn r x)
theorem start_zero : Start 0 (fun _ => Word.zero w) := fun x hx => p0_init x hx
theorem start_halted {c : ℕ} {r : Regs w 1021} (h : Halted c r) : Start c r :=
  fun x hx => p0_next c r h x hx
open Classical in
noncomputable def haltK (Q : Regs w 1021 → Prop) : Cont w := fun r m =>
  if Q r then PMF.pure (some (r, m, [])) else PMF.pure none
section multi
variable (N : Machine w 1021) (O : Oracle w)
  (hN : ∀ c r, Halted c r → N.step r = .halt)
  (S : ∀ c, PhS N O (P0 c) (Halted (c + 1)))
open Classical in
noncomputable def mrun {NL : ℕ} (A : Adversary w NL) :
    ℕ → ℕ → Regs w 1021 → Mem w → Hist w → PMF (Option (Hist w))
  | 0, _, _, _, h => PMF.pure (some h)
  | T + 1, c, r, m, h =>
    ((S c).W (haltK (Halted (c + 1))) (setIn r (A h).encode) m).bind fun
      | none => PMF.pure none
      | some (r', m', tr) =>
        if Halted (c + 1) r' then mrun A T (c + 1) r' m' (h ++ [(r' 0, tr)]) else PMF.pure none
include hN in
theorem mrun_ge {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1) (fuel : ℕ)
    (hf : ∀ c, (S c).k + 1 ≤ fuel) :
    ∀ T c r m h, Start c r → LeS (mrun N O S A T c r m h) (realRun N fuel O A T r m h) := by
  intro T
  induction T with
  | zero => intro c r m h _; exact leS_refl _
  | succ T ih =>
    intro c r m h hs
    have hp : P0 c (setIn r (A h).encode) := hs _ (addr_ne_marker hNL (A h))
    simp only [mrun, realRun]
    refine leS_bind_opt _ _ _ _ ?_ rfl ?_
    · refine leS_trans ((S c).mono (haltK (Halted (c + 1))) (fun r m => N.run O 1 r m) ?_ _ _ hp) ?_
      · intro r' m' hq
        simp only [haltK]; rw [if_pos hq]
        show LeS _ (N.run O (0 + 1) r' m')
        rw [run_succ_halt _ _ 0 r' m' (hN _ r' hq)]
        exact leS_refl _
      · exact leS_trans ((S c).dom 1 _ _ hp) (run_leS_mono N O _ _ _ _ (hf c))
    · rintro ⟨r', m', tr⟩
      simp only
      split_ifs with hq
      · exact ih (c + 1) r' m' _ (start_halted hq)
      · exact leS_none _
end multi
section oram
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
open Classical in
noncomputable def accFam (c : ℕ) : PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)) then
    accX a p O fP fB fE fC c h.1 h.2
  else PhS.bot _ O _ _
theorem oram_realRun_ge {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1) (fuel : ℕ)
    (hf : ∀ c, (accFam a p O fP fB fE fC c).k + 1 ≤ fuel) (T : ℕ) (m : Mem w) :
    LeS (mrun (oramM (withR a p)) O (accFam a p O fP fB fE fC) A T 0 (fun _ => Word.zero w) m [])
      (realRun (oramM (withR a p)) fuel O A T (fun _ => Word.zero w) m []) :=
  mrun_ge (oramM (withR a p)) O (fun _ r h => step_halt _ r h.1 h.2.1) _ A hNL fuel hf T 0 _ m []
    start_zero
end oram
end Headline.Rebuild
end
section
set_option autoImplicit false
namespace Headline.Restrict
open OblivRAM OblivRAMLib
variable {w K K' : ℕ}
def NoQuery (M : Machine w K) : Prop :=
  ∀ (r : Regs w K) (x : Fin 3 → Word w) (nx : Word w → Regs w K), M.step r ≠ Op.query x nx
theorem run_noQuery {M : Machine w K} (h : NoQuery M) (O O' : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (mem : Mem w), M.run O f r mem = M.run O' f r mem := by
  intro f
  induction f with
  | zero => intro r mem; rfl
  | succ f ih =>
    intro r mem
    cases hs : M.step r with
    | halt => rw [Machine.run_succ_halt M O f r mem hs, Machine.run_succ_halt M O' f r mem hs]
    | read a nx => rw [Machine.run_succ_read M O f r mem hs, Machine.run_succ_read M O' f r mem hs, ih]
    | write a v nx => rw [Machine.run_succ_write M O f r mem hs, Machine.run_succ_write M O' f r mem hs, ih]
    | sample m hm nx =>
      rw [Machine.run_succ_sample M O f r mem hs, Machine.run_succ_sample M O' f r mem hs]
      congr 1; funext i; exact ih _ _
    | query x nx => exact absurd hs (h r x nx)
theorem realRun_noQuery {M : Machine w K} (h : NoQuery M) {N : ℕ} (fuel : ℕ) (O O' : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (hh : Hist w),
      realRun M fuel O A T r mem hh = realRun M fuel O' A T r mem hh := by
  intro T
  induction T with
  | zero => intro r mem hh; rfl
  | succ T ih =>
    intro r mem hh
    rw [realRun_succ, realRun_succ, run_noQuery h O O']
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · rfl
    · exact ih _ _ _
end Headline.Restrict
end
section
set_option autoImplicit false
namespace Headline.RandOram
open OblivRAM OblivRAMLib Headline.Restrict Headline.RandAdv
variable {w K N : ℕ}
theorem realRun_eq_realExp {M : Machine w K} (hQ : NoQuery M) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) (T : ℕ) :
    realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] = realExp M fuel A T := by
  unfold realExp
  have : (fun O' => realRun M fuel O' A T (fun _ => Word.zero w) (fun _ => Word.zero w) []) =
      fun _ => realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] :=
    funext fun O' => realRun_noQuery hQ fuel O' O A T _ _ _
  rw [this, PMF.bind_const]
end Headline.RandOram
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
noncomputable def bindOut (G : Cont w) :
    Option (Regs w 1021 × Mem w × Trace) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (r, m, t) => (G r m).map (Machine.appendOut t)
theorem bindOut_appendOut (G : Cont w) (t1 : Trace) (z : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut G (Machine.appendOut t1 z) = (bindOut G z).map (Machine.appendOut t1) := by
  rcases z with _ | ⟨r, m, t⟩
  · simp [bindOut, Machine.appendOut, PMF.pure_map]
  · simp only [bindOut, Machine.appendOut, Option.map_some, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp
noncomputable def stopC : Cont w := fun r m => PMF.pure (some (r, m, []))
theorem bindOut_stop (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut stopC o = PMF.pure o := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, stopC, PMF.pure_map, Machine.appendOut]
section lin
variable {N : Machine w 1021} {O : Oracle w}
def Lin {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) : Prop :=
  ∃ L : Cont w, (∀ r m, P r → ∀ r' m' t, some (r', m', t) ∈ (L r m).support → Q r') ∧
    ∀ G r m, P r → S.W G r m = (L r m).bind (bindOut G)
theorem Lin.comp {P Q R : Regs w 1021 → Prop} {s1 : PhS N O P Q} {s2 : PhS N O Q R}
    (h1 : Lin s1) (h2 : Lin s2) : Lin (s1.comp s2) := by
  obtain ⟨L1, q1, e1⟩ := h1
  obtain ⟨L2, q2, e2⟩ := h2
  refine ⟨fun r m => (L1 r m).bind (bindOut L2), ?_, ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut] at h
    · simp only [bindOut, PMF.support_map, Set.mem_image] at h
      obtain ⟨z, hz, hz'⟩ := h
      rcases z with _ | ⟨r2, m2, t2⟩
      · simp [Machine.appendOut] at hz'
      · simp only [Machine.appendOut, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz'
        obtain ⟨rfl, rfl, -⟩ := hz'
        exact q2 r1 m1 (q1 r m hp r1 m1 t1 ho) _ _ _ hz
  · intro G r m hp
    show s1.W (s2.W G) r m = _
    rw [e1 _ r m hp, PMF.bind_bind]
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [e2 G r1 m1 (q1 r m hp r1 m1 t1 ho), PMF.map_bind, PMF.bind_map]
      congr 1; funext z
      exact (bindOut_appendOut G t1 z).symm
theorem Lin.idS {P : Regs w 1021 → Prop} : Lin (PhS.idS (N := N) (O := O) P) := by
  refine ⟨stopC, fun r m hp r' m' t h => ?_, fun G r m _ => ?_⟩
  · simp only [stopC, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.1]; exact hp
  · show G r m = _
    simp only [stopC, PMF.pure_bind, bindOut, Machine.appendOut, List.nil_append, Prod.mk.eta]
    rw [show (fun x : Regs w 1021 × Mem w × Trace => x) = id from rfl, Option.map_id, PMF.map_id]
theorem Lin.det {P Q : Regs w 1021 → Prop} (k : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 (d r m).2.1 (d r m).2.2 k)
    (hQ : ∀ r m, P r → Q (d r m).1) : Lin (PhS.det N O P Q k d hd hQ) := by
  refine ⟨fun r m => PMF.pure (some ((d r m).1, (d r m).2.1, (d r m).2.2)), fun r m hp r' m' t h => ?_,
    fun G r m _ => ?_⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact hQ r m hp
  · rw [PMF.pure_bind]; rfl
theorem Lin.skip {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = Access.skipOp (u r)) (hQ : ∀ r, P r → Q (u r)) :
    Lin (Access.PhS.skip N O P Q u hst hQ) :=
  Lin.det _ _ _ _
theorem Lin.bot {P Q : Regs w 1021 → Prop} : Lin (Access.PhS.bot N O P Q) :=
  ⟨fun _ _ => PMF.pure none, fun r m _ r' m' t h => by simp at h,
    fun G r m _ => by rw [PMF.pure_bind]; rfl⟩
theorem Lin.chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1)))
    (h : ∀ j, Lin (s j)) : ∀ n, Lin (PhS.chain I s n)
  | 0 => Lin.idS
  | n + 1 => Lin.comp (Lin.chain I s h n) (h n)
end lin
section dop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
theorem dkG_bindOut (G : Cont w) (r : Regs w 1021) (m : Mem w)
    (o : Option (Regs w 960 × Mem w × Hist w)) :
    dkG base Sp C G p r m o = (dkG base Sp C stopC p r m o).bind (bindOut G) := by
  rcases o with _ | ⟨rP, mP, hs⟩
  · simp [dkG, bindOut]
  · simp only [dkG]
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem Lin.dop : Lin (PhS.dop N O fP MP base Sp C NP hNP p InD hInD hst hw hlen hC hI) := by
  refine ⟨fun r m => (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind
    (dkG base Sp C stopC p r m), ?_, fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨rP, mP, hs⟩
    · simp [dkG] at h
    · simp only [dkG] at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨d1, d2, d3⟩ := dctl_props p r hs (by rw [hp.2.1]; simpa using hlen)
        exact ⟨hInD _ _ (stab_ext _ _) (hInD _ _ d1 hp.1), by rw [pc_ext, d2, hp.2.1, Nat.zero_add],
          by rw [md_ext]; exact d3 hp.2.2⟩
      · simp at h
  · show (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind (dkG base Sp C G p r m) = _
    rw [PMF.bind_bind]
    congr 1; funext o
    exact dkG_bindOut base Sp C p G r m o
end dop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (CCall.ldW sb r mem i) i) = CCall.ldOp sb nxt (setLx (CCall.ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (CCall.ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i) =
      CCall.svOp sb nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) 990)))
theorem Lin.ccall :
    Lin (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret hS hQ) := by
  refine ⟨fun r m => ccWG O c sb nxt2 stopC (nxt (setLx (CCall.ldW sb r m 990) 990)) m f, ?_,
    fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    simp only [ccWG, PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp at h
    · simp only at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact hQ r m hp ri ti.length
      · simp at h
  · show ccWG O c sb nxt2 G (nxt (setLx (CCall.ldW sb r m 990) 990)) m f = _
    simp only [ccWG, PMF.bind_bind]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [bindOut]
    · simp only
      split_ifs
      · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
          List.append_nil]
      · rw [PMF.pure_bind]; rfl
end comb
section acc
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
theorem lin_sLev (j : ℕ) : Lin (sLev a O hw fC hLw hcC c j) := by
  unfold sLev
  split_ifs
  · exact Lin.comp (Lin.skip _ _ _) (by unfold sCall; apply Lin.ccall)
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_sLoop : Lin (sLoop a O hw fC hLw hcC c) :=
  Lin.comp (Lin.chain _ _ (lin_sLev a O hw fC hLw hcC c) a.L) (Lin.skip _ _ _)
theorem lin_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    Lin (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) :=
  Lin.comp (Lin.skip _ _ _) (Lin.comp (by unfold sLk; apply Lin.dop) (Lin.comp (Lin.skip _ _ _)
    (Lin.comp (Lin.det _ _ _ _) (Lin.comp (lin_sLoop a O hw fC hLw hcC c) (Lin.comp (Lin.det _ _ _ _)
      (Lin.comp (by unfold sIn; apply Lin.dop) (Lin.skip _ _ _)))))))
theorem lin_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    Lin (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue) :=
  Lin.comp (lin_accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.skip _ _ _))
end acc
section obs
variable (bP SpP sbP : ℕ)
def kapR (e : ℕ) (r : Regs w 1021) : Regs w 1021 := fun i =>
  if e ≤ i.val ∧ i.val < 3 then Word.zero w else r i
def kapM (m : Mem w) : Mem w := fun x => if sbP ≤ x ∧ x < sbP + 990 then Word.zero w else m x
theorem kap_jr (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (h : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    kapR e r = kapR e (inst bP SpP sbP (.win e) rh mh rP mP).1 ∧
      kapM sbP m = kapM sbP (inst bP SpP sbP (.win e) rh mh rP mP).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨funext fun i => ?_, funext fun x => ?_⟩
  · simp only [kapR, inst, PForm.instR]
    by_cases hi : e ≤ i.val ∧ i.val < 3
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi]
      by_cases h3' : 3 ≤ i.val ∧ i.val < 963
      · rw [dif_pos h3']; exact h3 i h3'
      · rw [dif_neg h3']
        by_cases hl : i.val < 3
        · exact h2 i (by omega) hl
        · exact h1 i (by omega)
  · simp only [kapM, inst]
    split_ifs with hx
    · rfl
    · exact h4 x (by omega)
theorem jr_kap (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} :
    JR bP SpP sbP (.win e) rh mh rP mP r m ↔ JR bP SpP sbP (.win e) rh mh rP mP (kapR e r) (kapM sbP m) := by
  have k1 : ∀ i : Fin (1021 + 3), ¬ (e ≤ i.val ∧ i.val < 3) → kapR e r i = r i := fun i hi => by
    simp only [kapR]; rw [if_neg hi]
  have k2 : ∀ x, (x < sbP ∨ sbP + 990 ≤ x) → kapM sbP m x = m x := fun x hx => by
    simp only [kapM]; rw [if_neg (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [k1 i (by omega)]; exact h1 i hi
    · rw [k1 i (by omega)]; exact h2 i hi h3'
    · rw [k1 i (by omega)]; exact h3 i hi
    · rw [k2 x hx]; exact h4 x hx
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [← k1 i (by omega)]; exact h1 i hi
    · rw [← k1 i (by omega)]; exact h2 i hi h3'
    · rw [← k1 i (by omega)]; exact h3 i hi
    · rw [← k2 x hx]; exact h4 x hx
noncomputable def kapC (e : ℕ) : Cont w := fun r m => PMF.pure (some (kapR e r, kapM sbP m, []))
theorem kapC_jins (e : ℕ) (Q : Regs w 1021 → Prop) : JIns bP SpP sbP (.win e) Q (kapC sbP e) := by
  intro rh mh rP mP r m _ hJ _
  obtain ⟨e1, e2⟩ := kap_jr bP SpP sbP e hJ
  simp only [kapC, e1, e2]
noncomputable def kernF {β : Type} (md : Md) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) :
    Option (CS w × Regs w 960 × Mem w × Hist w) → PMF (Option β)
  | some ((some (rh, mh, t), _), rP, mP, _) =>
    F (some ((inst bP SpP sbP md rh mh rP mP).1, (inst bP SpP sbP md rh mh rP mP).2, t))
  | _ => PMF.pure none
def OInv {β : Type} (md : Md) (Q : Regs w 1021 → Prop)
    (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) : Prop :=
  F none = PMF.pure none ∧ ∀ rh mh rP mP r m t, JR bP SpP sbP md rh mh rP mP r m → HZ SpP mP →
    Q (inst bP SpP sbP md rh mh rP mP).1 →
      F (some (r, m, t)) = F (some ((inst bP SpP sbP md rh mh rP mP).1,
        (inst bP SpP sbP md rh mh rP mP).2, t))
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
theorem lin_stop {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} (hL : Lin S) (r : Regs w 1021) (m : Mem w)
    (hp : P r) : ∃ L : PMF (Option (Regs w 1021 × Mem w × Trace)),
      (∀ r' m' t, some (r', m', t) ∈ L.support → Q r') ∧ S.W stopC r m = L ∧
        ∀ G, S.W G r m = L.bind (bindOut G) := by
  obtain ⟨L, hq, hW⟩ := hL
  refine ⟨L r m, hq r m hp, ?_, fun G => hW G r m hp⟩
  rw [hW stopC r m hp]
  conv_rhs => rw [← PMF.bind_pure (L r m)]
  congr 1; funext o; exact bindOut_stop o
def kapO (e : ℕ) : Option (Regs w 1021 × Mem w × Trace) → Option (Regs w 1021 × Mem w × Trace) :=
  Option.map fun z => (kapR e z.1, kapM sbP z.2.1, z.2.2)
theorem bindOut_kapC (e : ℕ) (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut (kapC sbP e) o = PMF.pure (kapO sbP e o) := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, kapC, kapO, PMF.pure_map, Machine.appendOut]
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem dueU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (dueU a r) (dueU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [dueU, d.ctr]
  split_ifs <;> simp only [CCall.setPh, Function.update_apply] <;> split_ifs <;> first | rfl | exact h i hi
theorem dueU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : dueU a r i = r i := by
  simp only [dueU]
  split_ifs <;> simp only [CCall.setPh] <;> rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide))]
theorem qi_P11 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
theorem halted_agree {c : ℕ} {r r' : Regs w 1021}
    (h : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → r i = r' i) (hq : Halted c r) :
    Halted c r' := by
  obtain ⟨e1, -, -, -, e5⟩ := hi_reads (fun i hi => h i (Or.inr hi) : HiEq r r')
  exact ⟨e1 ▸ hq.1, by rw [← h 1 (Or.inl (by decide))]; exact hq.2.1, e5 c hq.2.2⟩
theorem inst_agree (rh : Regs w 1021) (mh : Mem w) (rP : Regs w 960) (mP : Mem w) (e : ℕ)
    (i : Fin (1021 + 3)) (hi : i.val < 3 ∨ 963 ≤ i.val) :
    (inst a.baseP a.SpP a.sbP (.win e) rh mh rP mP).1 i = rh i := by
  simp only [inst, PForm.instR]; rw [dif_neg (by omega)]
theorem qi_halted (c : ℕ) : QI a.baseP a.SpP a.sbP (.win 2) (Halted (w := w) c) := by
  intro rh mh rP mP r m hJ hq
  refine halted_agree (fun i hi => ?_) hq
  rw [inst_agree a rh mh rP mP 2 i (by omega)]
  rcases hi with hi | hi
  · exact hJ.2.1 i hi (by omega)
  · exact hJ.1 i hi
theorem ansU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (h3 : 3 ≤ i.val) (hi : i.val < 963) :
    ansU r i = r i := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
theorem ansU_0 (r : Regs w 1021) : ansU r 0 = r anR := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ CCall.phR by decide),
    Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ 1 by decide), Function.update_self]
theorem ansU_1 (r : Regs w 1021) : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (1 : Fin (1021 + 3)) ≠ CCall.phR by decide), Function.update_self]
theorem jr_ans {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021}
    {m : Mem w} (hJ : JR a.baseP a.SpP a.sbP (.win 0) rh mh rP mP r m) :
    JR a.baseP a.SpP a.sbP (.win 2) (ansU rh) mh rP mP (ansU r) m := by
  obtain ⟨h1, -, h3, h4⟩ := hJ
  have key : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → ansU r i = ansU rh i := by
    intro i hi
    rcases hi with hi | hi
    · obtain h0 | h1' : i.val = 0 ∨ i.val = 1 := by omega
      · have e : i = 0 := Fin.ext (by simp [h0])
        subst e
        rw [ansU_0, ansU_0]
        exact h1 _ (by decide)
      · have e : i = 1 := Fin.ext (by simp [h1'])
        subst e
        rw [ansU_1, ansU_1]
    · simp only [ansU, CCall.setPh]
      by_cases hp : i = CCall.phR
      · subst hp; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hp, Function.update_of_ne hp,
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
        exact h1 i hi
  refine ⟨fun i hi => key i (Or.inr hi), fun i hi _ => key i (Or.inl hi), fun i h => ?_, h4⟩
  rw [ansU_lo r i h.1 h.2]; exact h3 i h
end fin
section mrun
open Headline.Access Headline.Rebuild
theorem cntQ_liftH (p : List (PIns (CS w) w)) : cntQ (p.map liftH) = cntQ p := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [liftH, cntQ, ih]
section q
variable (MP : Machine w 960) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
theorem qexec_liftH : ∀ (p : List (PIns (CS w) w)) (h : Hist w) (s : CS w) (r : Regs w 960) (m : Mem w),
    qexec MP O fP NP hNP (p.map liftH) (h, s) r m =
      (qexec MP O fP NP hNP p s r m).map (Option.map fun z => ((h, z.1), z.2.1, z.2.2.1, z.2.2.2)) := by
  intro p
  induction p with
  | nil => intro h s r m; simp [qexec, PMF.pure_map]
  | cons i p ih =>
    intro h s r m
    cases i with
    | up u => exact ih h (u s) r m
    | acc q u =>
      simp only [List.map_cons, liftH, qexec, PMF.map_bind]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp [PMF.pure_map]
      · dsimp only
        rw [ih, PMF.map_comp, PMF.map_comp]
        congr 1; funext x; rcases x with _ | ⟨a', b', c', d'⟩ <;> rfl
theorem supp_appendG {σ : Type} (p q : List (PIns σ w)) (s : σ) (rP : Regs w 960) (mP : Mem w)
    (x' : σ) (rP' : Regs w 960) (mP' : Mem w) (hs : Hist w)
    (h : some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (p ++ q) s rP mP).support) :
    ∃ x1 rP1 mP1 h1, some (x1, rP1, mP1, h1) ∈ (qexec MP O fP NP hNP p s rP mP).support ∧
      ∃ h2, some (x', rP', mP', h2) ∈ (qexec MP O fP NP hNP q x1 rP1 mP1).support := by
  rw [qexec_append, PMF.mem_support_bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  rcases o with _ | ⟨x1, rP1, mP1, h1⟩
  · simp [qk] at h
  · simp only [qk, PMF.support_map, Set.mem_image] at h
    obtain ⟨y, hy, hy'⟩ := h
    rcases y with _ | ⟨x2, rP2, mP2, h2⟩
    · simp at hy'
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy'
      obtain ⟨rfl, rfl, rfl, -⟩ := hy'
      exact ⟨x1, rP1, mP1, h1, ho, h2, hy⟩
end q
theorem cntQ_progM {V : ℕ → Type} (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL)
    (n : ℕ → ℕ) (hc : ∀ c v, cntQ (prog c v) = n c) :
    ∀ T c v, cntQ (progM prog A T c v) = ∑ i ∈ Finset.range T, n (c + i) := by
  intro T
  induction T with
  | zero => intro c v; rfl
  | succ T ih =>
    intro c v
    simp only [progM, cntQ, cntQ_append, cntQ_liftH, hc, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    omega
noncomputable def kS : Option (MS w × Hist w) → PMF (Option (Hist w))
  | some ((h, some _, _), _) => PMF.pure (some h)
  | _ => PMF.pure none
noncomputable def kM (o : Option (MS w × Regs w 960 × Mem w × Hist w)) : PMF (Option (Hist w)) :=
  kS (o.map fun x => (x.1, x.2.2.2))
theorem kM_prepend (hs : Hist w) (μ : PMF (Option (MS w × Regs w 960 × Mem w × Hist w))) :
    (μ.map (Option.map fun x => (x.1, x.2.1, x.2.2.1, hs ++ x.2.2.2))).bind kM = μ.bind kM := by
  rw [PMF.bind_map]
  congr 1; funext o
  rcases o with _ | ⟨⟨h, _ | _, _⟩, _, _, _⟩ <;> rfl
theorem lin_haltK {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {S : PhS N O P Q}
    (hL : Lin S) (r : Regs w 1021) (m : Mem w) (hp : P r) : S.W (haltK Q) r m = S.W stopC r m := by
  obtain ⟨L, hq, hW⟩ := hL
  rw [hW _ r m hp, hW _ r m hp]
  refine bind_congr_supp' _ _ _ fun o ho => ?_
  rcases o with _ | ⟨r', m', t⟩
  · rfl
  · simp only [bindOut, haltK, stopC]
    rw [if_pos (hq r m hp r' m' t ho)]
theorem jr_setIn (bP SpP sbP : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (hJ : JR bP SpP sbP (.win 2) rh mh rP mP r m) (x : Fin 3 → Word w) :
    JR bP SpP sbP (.win 3) (setIn rh x) mh rP mP (setIn r x) m := by
  obtain ⟨h1, -, h3, h4⟩ := hJ
  refine ⟨fun i hi => ?_, fun i _ hi => ?_, fun i h => ?_, h4⟩
  · simp only [setIn]; rw [dif_neg (by omega), dif_neg (by omega)]; exact h1 i hi
  · simp only [setIn]; rw [dif_pos hi, dif_pos hi]
  · simp only [setIn]; rw [dif_neg (by omega)]; exact h3 i h
theorem jr_zero (bP SpP sbP e : ℕ) :
    JR bP SpP sbP (.win e) (fun _ => Word.zero w) (fun _ => Word.zero w) (fun _ => Word.zero w)
      (fun _ => Word.zero w) (fun _ => Word.zero w) (fun _ => Word.zero w) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun x _ => by
    simp only [merge]; split_ifs <;> rfl⟩
section main
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w) (S : ∀ c, PhS N O (P0 c) (Halted (c + 1))) {NL : ℕ} (A : Adversary w NL)
  (hNL : NL ≤ 2 ^ w - 1)
  {V : ℕ → Type} (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w))
  (hd : ∀ c v y rP mP x' rP' mP' hs,
    some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog c v) (none, y) rP mP).support → x'.1 = none)
  (hu : ∀ c rh mh rP mP r m t0 y, P0 c r → JR bP SpP sbP (.win 3) rh mh rP mP r m → HZ SpP mP →
    ∀ v x' rP' mP' hs rh' mh' t',
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog c v) (some (rh, mh, t0), y) rP mP).support →
      x'.1 = some (rh', mh', t') →
        Halted (c + 1) (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 ∧ HZ SpP mP')
  (hO : ∀ c (β : Type) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)),
    OInv bP SpP sbP (.win 2) (Halted (c + 1)) F →
      ∀ rh mh rP mP r m y, P0 c r → JR bP SpP sbP (.win 3) rh mh rP mP r m → HZ SpP mP →
        ((S c).W stopC r m).bind F =
          (ν c).bind fun v => (qexec MP O fP NP hNP (prog c v) (some (rh, mh, []), y) rP mP).bind
            (kernF bP SpP sbP (.win 2) F))
  (hLin : ∀ c, Lin (S c))
include hd in
theorem progM_dead : ∀ T c (v : VT V T c) (h : Hist w) (y : DS w × Hist w) rP mP x' rP' mP' hs,
    some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (progM prog A T c v) (h, none, y) rP mP).support →
      x'.2.1 = none := by
  intro T
  induction T with
  | zero =>
    intro c v h y rP mP x' rP' mP' hs hx
    simp only [progM, qexec, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hx
    rw [hx.1]
  | succ T ih =>
    intro c v h y rP mP x' rP' mP' hs hx
    change some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP ((prog c v.1).map liftH ++
      PIns.up (endU c) :: progM prog A T (c + 1) v.2) (h, none, y) rP mP).support at hx
    obtain ⟨x1, rP1, mP1, h1, hx1, h2, hx2⟩ := supp_appendG MP O fP NP hNP _ _ _ _ _ _ _ _ _ hx
    rw [qexec_liftH, PMF.support_map] at hx1
    obtain ⟨o, ho, ho'⟩ := hx1
    rcases o with _ | ⟨z, rz, mz, hz⟩
    · cases ho'
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho'
      obtain ⟨rfl, rfl, rfl, -⟩ := ho'
      have e := hd c v.1 y rP mP z rz mz hz ho
      obtain ⟨z1, z2⟩ := z
      simp only at e; subst e
      exact ih (c + 1) v.2 h z2 rz mz x' rP' mP' h2 hx2
include hd in
theorem progM_dead_bind (T c : ℕ) (v : VT V T c) (h : Hist w) (y : DS w × Hist w) (rP : Regs w 960)
    (mP : Mem w) : (qexec MP O fP NP hNP (progM prog A T c v) (h, none, y) rP mP).bind kM = PMF.pure none :=
  bind_const_supp _ _ _ fun o ho => by
    rcases o with _ | ⟨x', rP', mP', hs⟩
    · rfl
    · have e := progM_dead MP fP NP hNP O A prog hd T c v h y rP mP x' rP' mP' hs ho
      obtain ⟨h', z, y'⟩ := x'
      simp only at e; subst e; rfl
open Classical in
include hNL hd hu hO hLin in
theorem pf_mrun_aux : ∀ T c h rh mh rP mP r m t y, Start c r →
    JR bP SpP sbP (.win 2) rh mh rP mP r m → HZ SpP mP →
    mrun N O S A T c r m h = (muT ν T c).bind fun v =>
      (qexec MP O fP NP hNP (progM prog A T c v) (h, some (rh, mh, t), y) rP mP).bind kM := by
  intro T
  induction T with
  | zero =>
    intro c h rh mh rP mP r m t y _ _ _
    simp only [mrun, muT, progM, qexec, PMF.pure_bind]
    rw [PMF.bind_const]; rfl
  | succ T ih =>
    intro c h rh mh rP mP r m t y hs hJ hz
    set x := (A h).encode with hxdef
    have hp : P0 c (setIn r x) := hs _ (addr_ne_marker hNL (A h))
    have hJ3 := jr_setIn bP SpP sbP hJ x
    let F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option (Hist w)) := fun
      | none => PMF.pure none
      | some (r', m', tr) =>
        if Halted (c + 1) r' then mrun N O S A T (c + 1) r' m' (h ++ [(r' 0, tr)]) else PMF.pure none
    have hF : OInv bP SpP sbP (.win 2) (Halted (c + 1)) F := by
      refine ⟨rfl, fun rh' mh' rP' mP' r' m' t' hJ' hz' hq => ?_⟩
      have hq' : Halted (c + 1) r' := halted_agree (fun i hi => ?_) hq
      · simp only [F]
        rw [if_pos hq', if_pos hq]
        have e0 : r' 0 = (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 0 := by
          rw [hJ'.2.1 0 (by decide) (by decide)]
          simp only [inst, PForm.instR]; rw [dif_neg (by decide)]
        rw [e0, ih (c + 1) _ rh' mh' rP' mP' r' m' [] y (start_halted hq') hJ' hz',
          ih (c + 1) _ rh' mh' rP' mP' _ _ [] y (start_halted hq) (jr_inst _ _ _ _ _ _ _ _) hz']
      · have e : (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 i = rh' i := by
          simp only [inst, PForm.instR]; rw [dif_neg (by omega)]
        rw [e]
        rcases hi with hi | hi
        · exact (hJ'.2.1 i hi (by omega)).symm
        · exact (hJ'.1 i hi).symm
    have hmr : mrun N O S A (T + 1) c r m h =
        ((S c).W (haltK (Halted (c + 1))) (setIn r x) m).bind F := rfl
    rw [hmr, lin_haltK (hLin c) _ _ hp, hO c _ F hF _ _ _ _ _ _ y hp hJ3 hz]
    simp only [muT, PMF.bind_bind]
    congr 1; funext a
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    have hprog : ∀ b : VT V T (c + 1), qexec MP O fP NP hNP (progM prog A (T + 1) c (pairVT a b))
        (h, some (rh, mh, t), y) rP mP = (qexec MP O fP NP hNP (prog c a) (some (setIn rh x, mh, []), y)
          rP mP).bind fun o => qk MP O fP NP hNP (PIns.up (endU c) :: progM prog A T (c + 1) b)
            (o.map fun z => ((h, z.1), z.2.1, z.2.2.1, z.2.2.2)) := by
      intro b
      change qexec MP O fP NP hNP ((prog c a).map liftH ++ PIns.up (endU c) :: progM prog A T (c + 1) b)
        (reqU A (h, some (rh, mh, t), y)) rP mP = _
      rw [qexec_append]
      simp only [reqU, Option.map_some]
      rw [qexec_liftH, PMF.bind_map]
      rfl
    simp only [hprog, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs'⟩
    · simp only [kernF, Option.map_none, qk, PMF.pure_bind]
      rw [PMF.bind_const]; rfl
    · simp only [kernF, Option.map_some, qk]
      refine (PMF.bind_const (muT ν T (c + 1)) _).symm.trans ?_
      congr 1; funext b
      rw [kM_prepend]
      exact (progM_dead_bind MP fP NP hNP O A prog hd T (c + 1) b h y' rP' mP').symm
    · obtain ⟨q1, z1⟩ := hu c _ _ rP mP _ m [] y hp hJ3 hz a _ rP' mP' hs' rh' mh' t' ho rfl
      simp only [kernF, Option.map_some, qk]
      have hH : Halted (c + 1) rh' ↔ Halted (c + 1) (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 := by
        have e : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) →
            rh' i = (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 i := fun i hi => by
          simp only [inst, PForm.instR]; rw [dif_neg (by omega)]
        exact ⟨halted_agree e, halted_agree fun i hi => (e i hi).symm⟩
      have e0 : (inst bP SpP sbP (.win 2) rh' mh' rP' mP').1 0 = rh' 0 := by
        simp only [inst, PForm.instR]; rw [dif_neg (by decide)]
      simp only [F]
      rw [if_pos q1, e0, ih (c + 1) _ rh' mh' rP' mP' _ _ t' y' (start_halted q1) (jr_inst _ _ _ _ _ _ _ _) z1]
      congr 1; funext b
      rw [kM_prepend]
      change _ = (qexec MP O fP NP hNP (progM prog A T (c + 1) b)
        (endU c (h, some (rh', mh', t'), y')) rP' mP').bind kM
      simp only [endU]
      rw [if_pos (hH.2 q1)]
end main
end mrun
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section mon
variable {N : Machine w 1021} {O : Oracle w}
theorem Lin.of_mon {P Q : Regs w 1021 → Prop} {S : PhS N O P Q}
    (h : ∀ G r m, P r → S.W G r m = (S.W stopC r m).bind (bindOut G)) : Lin S := by
  refine ⟨S.W stopC, fun r m hp r' m' t hy => ?_, h⟩
  by_contra hq
  have hle := S.mono stopC (Rebuild.haltK Q) (fun r m hq' => by
    simp only [stopC, Rebuild.haltK]; rw [if_pos hq']; exact leS_refl _) r m hp
  rw [h (Rebuild.haltK Q) r m hp] at hle
  have h1 := hle (r', m', t)
  rw [PMF.bind_apply] at h1
  have h0 : ∀ z, bindOut (Rebuild.haltK Q) z (some (r', m', t)) = 0 := by
    intro z
    rcases z with _ | ⟨r'', m'', t''⟩
    · simp [bindOut]
    · simp only [bindOut, Rebuild.haltK]
      split_ifs with hq''
      · simp only [PMF.pure_map, Machine.appendOut, Option.map_some, List.append_nil, PMF.pure_apply,
          Option.some.injEq, Prod.mk.injEq]
        rw [if_neg]
        rintro ⟨rfl, -, -⟩; exact hq hq''
      · simp [PMF.pure_map, Machine.appendOut]
  simp only [h0, mul_zero, tsum_zero, nonpos_iff_eq_zero] at h1
  exact (PMF.mem_support_iff _ _).1 hy h1
end mon
theorem mon_pcWG (O : Oracle w) (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (G : Cont w) (rL : Regs w 1021)
    (memL : Mem w) (f : ℕ) :
    pcWG O c tpre post G rL memL f = (pcWG O c tpre post stopC rL memL f).bind (bindOut G) := by
  simp only [pcWG, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨ri, mi, ti⟩
  · simp [bindOut]
  · simp only
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem bind_bindOut_map (G : Cont w) (t : Trace) (μ : PMF (Option (Regs w 1021 × Mem w × Trace))) :
    (μ.bind (bindOut G)).map (Machine.appendOut t) = (μ.map (Machine.appendOut t)).bind (bindOut G) := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext z
  exact (bindOut_appendOut G t z).symm
theorem mon_glK (X Y G : Cont w) (hXY : ∀ r m, X r m = (Y r m).bind (bindOut G)) (g : GOp w) (j : ℕ)
    (r : Regs w 1021) (m : Mem w) : glK X g j r m = (glK Y g j r m).bind (bindOut G) := by
  cases g with
  | rd a u => simp only [glK]; rw [hXY, bind_bindOut_map]
  | wr a v => simp only [glK]; rw [hXY, bind_bindOut_map]
  | nop => simp only [glK]; rw [hXY]
section pcall
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (kpre kpost f : ℕ)
  (pre : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpre : ∀ r m, P r → DetExec N O r m (pre r m).1 (pre r m).2.1 (pre r m).2.2 kpre)
  (hselL : ∀ r m, P r → sel (pre r m).1 = some c)
  (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpost : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w),
    DetExec N O (gpost c (pre r m).1 ri k) m' (post (gpost c (pre r m).1 ri k) m').1
      (post (gpost c (pre r m).1 ri k) m').2.1 (post (gpost c (pre r m).1 ri k) m').2.2 kpost)
  (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w), Q (post (gpost c (pre r m).1 ri k) m').1)
theorem lin_pcall :
    Lin (PhS.pcall N sel hsel hdep O P Q c hC kpre kpost f pre hpre hselL post hpost hQ) :=
  Lin.of_mon fun G _ _ _ => mon_pcWG O c _ post G _ _ f
end pcall
section loop
variable (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
theorem mon_lpWG (G : Cont w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w),
    lpWG O fP MP base Sp C NP hNP q g G k j r m =
      (lpWG O fP MP base Sp C NP hNP q g stopC k j r m).bind (bindOut G) := by
  intro k
  induction k with
  | zero =>
    intro j r m
    simp only [lpWG, stopC, PMF.pure_bind, bindOut, appendOut_nil, PMF.map_id]
  | succ k ih =>
    intro j r m
    simp only [lpWG, PMF.bind_bind]
    congr 1; funext o
    rw [dkG_bindOut base Sp C (q j) (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g G k (j + 1)) (g j) j r' m')
      r m o, dkG_bindOut base Sp C (q j)
        (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g stopC k (j + 1)) (g j) j r' m') r m o,
      PMF.bind_bind]
    congr 1; funext z
    rcases z with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [mon_glK _ _ G (fun r m => ih (j + 1) r m) (g j) j r1 m1, bind_bindOut_map]
end loop
section acc
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
theorem lin_sCirc (N : Machine w 1021) (hw : 990 < 2 ^ w) (k : ℕ) (hk : k + 1 < 2 ^ w)
    (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : Lin (sCirc N O hw k hk cf c hz hcs hcc) := by
  unfold sCirc
  refine Lin.of_mon fun G r m _ => ?_
  dsimp only [PhS.circ]
  rw [PMF.bind_bind]
  congr 1; funext t
  simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
    List.append_nil]
theorem lin_sCEnd (N : Machine w 1021) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : Lin (sCEnd N O k cf c nx Q hs hQ) :=
  Lin.skip _ _ _
theorem lin_sLevX (hw : 990 < 2 ^ w) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
    (c j : ℕ) : Lin (sLevX a p O hw fE hLw hcCE c j) := by
  unfold sLevX
  split_ifs
  · refine Lin.comp (Lin.skip _ _ _) ?_
    unfold sExt PhS.ecall
    apply lin_pcall
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_rbS (c : ℕ) (H : RHyp a p c) : Lin (rbS a p O fP fB fE c H) := by
  refine Lin.comp (Lin.skip _ _ _) (Lin.comp ?_ (Lin.comp (Lin.skip _ _ _) (Lin.comp (Lin.det _ _ _ _)
    (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp
      (Lin.chain _ _ (lin_sLevX a p O fE H.hw H.hLw H.hcCE c) a.L) (Lin.comp (Lin.skip _ _ _)
        (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp ?_
          (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp (Lin.det _ _ _ _)
            (Lin.comp ?_ (Lin.skip _ _ _)))))))))))))))
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0)
      (gX p.xout) G p.nX 0 r m
  · unfold sBld PhS.bcall
    apply lin_pcall
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB)
      (gB p.src) G (p.nB c + 1) 0 r m
theorem lin_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    Lin (accR a p O fP fB fE fC c H Hr hdue) :=
  Lin.comp (lin_accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.comp (lin_rbS a p O fP fB fE (c + 1) Hr) (Lin.skip _ _ _)))
theorem lin_accX (c : ℕ) (H : AHyp a c) (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    Lin (accX a p O fP fB fE fC c H Hr) := by
  unfold accX
  split_ifs with hd
  · exact lin_accR a p O fP fB fE fC c H (Hr hd) hd
  · exact lin_accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII _
theorem lin_accFam (c : ℕ) : Lin (accFam a p O fP fB fE fC c) := by
  unfold accFam
  split_ifs with h
  · exact lin_accX a p O fP fB fE fC c h.1 h.2
  · exact Lin.bot
end acc
theorem hm_setPc (k : ℕ) : HiMap (w := w) fun r => setPc r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_setMd (k : ℕ) : HiMap (w := w) fun r => setMd r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_saveG : HiMap (w := w) Access.saveG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.saveG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.saveG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
theorem hm_restoreG : HiMap (w := w) Access.restoreG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.restoreG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.restoreG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem qi_R10 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (R10 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_ph10 (md : Md) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => phOf r = 10 ∧ Ok c r) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_L0 (md : Md) (k c : ℕ) : QI a.baseP a.SpP a.sbP md (L0 (w := w) k c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, e4, e5, e6, -⟩ := hiR h c
    exact ⟨⟨e1 ▸ hq.1.1, e6.1 hq.1.2⟩, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_P11' (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem hm_r10U : HiMap (w := w) r10U :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_setPh 12)))
theorem hm_spR : HiMap (w := w) spR := (hm_setPh 14).comp ((hm_setLx 0).comp hm_saveG)
theorem hm_bI : HiMap (w := w) bI :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_restoreG.comp (hm_setPh 27))))
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
theorem hm_setDS (s : DS w) : HiMap (w := w) fun r => setDS r s := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [setDS]
    split_ifs
    · rfl
    · exact h i hi
  · simp only [setDS]; rw [dif_neg (by omega)]
theorem hm_nxL (j : ℕ) (s : DS w) : HiMap (w := w) fun r => nxL r j s :=
  (hm_setPc 0).comp ((hm_setLx (j + 1)).comp (hm_setDS s))
section glue
def GAv (bP SpP sbP : ℕ) : GOp w → Prop
  | .rd a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .wr a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .nop => True
theorem glS_det (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (hs : N.step r = glOp g j r) :
    DetExec N O r m (Flat.glS g j r m).1 (Flat.glS g j r m).2.1 (Flat.glS g j r m).2.2 1 := by
  cases g with
  | rd a u => exact DetExec.read hs (DetExec.refl _ _)
  | wr a v => exact DetExec.write hs (DetExec.refl _ _)
  | nop => exact DetExec.skip hs (DetExec.refl _ _)
theorem glS_fst (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    ∃ s, (Flat.glS g j r m).1 = nxL r j s := by
  cases g with
  | rd a u => exact ⟨_, rfl⟩
  | wr a v => exact ⟨_, rfl⟩
  | nop => exact ⟨_, rfl⟩
theorem glK_eq (X : Cont w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    glK X g j r m = (X (Flat.glS g j r m).1 (Flat.glS g j r m).2.1).map
      (Machine.appendOut (Flat.glS g j r m).2.2) := by
  cases g with
  | rd a u => rfl
  | wr a v => rfl
  | nop => simp only [glK, Flat.glS, appendOut_nil, PMF.map_id]
noncomputable def PhS.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w)
    (j : ℕ) (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1) :
    PhS N O P Q :=
  PhS.det N O P Q 1 (fun r m => Flat.glS g j r m) (fun r m hp => glS_det N O g j r m (hs r hp)) hQ
variable (bP SpP sbP : ℕ)
theorem jr_upd {e : ℕ} {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) (a : ℕ)
    (ha : a < bP ∨ bP + SpP ≤ a) (v : Word w) :
    JR bP SpP sbP (.win e) rh (Function.update mh a v) rP mP r (Function.update m a v) := by
  refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa
    simp only [merge, Function.update_self]
    rw [if_neg (by omega)]
  · rw [Function.update_of_ne hxa, hJ.2.2.2 x hx]
    simp only [merge]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hxa]
theorem jr_glue (g : GOp w) (j : ℕ) (hg : GAv bP SpP sbP g) {rh : Regs w 1021} {mh : Mem w}
    {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win 0) rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (Flat.glS g j rh mh).1 (Flat.glS g j rh mh).2.1 rP mP (Flat.glS g j r m).1
      (Flat.glS g j r m).2.1 ∧ (Flat.glS g j r m).2.2 = (Flat.glS g j rh mh).2.2 := by
  have hD : getDS r = getDS rh := getDS_hi hJ.1
  have hm : ∀ a, (a < bP ∨ bP + SpP ≤ a) → (a < sbP ∨ sbP + 990 ≤ a) → m a = mh a := fun a h1 h2 => by
    rw [hJ.2.2.2 a h2]; simp only [merge]; rw [if_neg (by omega)]
  cases g with
  | rd a u =>
    simp only [Flat.glS]
    rw [hD, hm a hg.1 hg.2]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
  | wr a v =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_upd bP SpP sbP (jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ) a hg.1 _,
      trivial⟩
  | nop =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
def LI (j : ℕ) (r : Regs w 1021) : Prop := (InP r ∧ lxOf r = j) ∧ pcOf r = 0 ∧ mdOf r = 0
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  unfold lxOf; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
include hInP in
theorem inDj_stab (j : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InP r' ∧ lxOf r' = j) :
    InP r ∧ lxOf r = j :=
  ⟨hInP _ _ h h'.1, (lx_stab h).trans h'.2⟩
include hInP hInX hn in
theorem glue_LI (j : ℕ) (hj : j < n) (r : Regs w 1021) (m : Mem w)
    (h : (InP r ∧ lxOf r = j) ∧ pcOf r = (q j).length ∧ mdOf r = 0) :
    LI InP (j + 1) (Flat.glS (g j) j r m).1 := by
  obtain ⟨s, hs⟩ := glS_fst (g j) j r m
  rw [hs]
  exact ⟨⟨inP_nxL InP hInP hInX r j s h.1.1, lx_nxL r (by omega) s⟩, pc_nxL r j s,
    by rw [md_nxL]; exact h.2.2⟩
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itP (j : ℕ) (hj : j < n) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  (PhS.dop N O fP MP bP SpP C NP hNP (q j) (fun r => InP r ∧ lxOf r = j) (inDj_stab InP hInP j)
    (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj)).comp
    (PhS.glue N O _ _ (g j) j (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
      (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h))
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itS (j : ℕ) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  if hj : j < n then itP bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j hj
  else Access.PhS.bot N O _ _
include hInP hInX hlen hn hst hgl hw hC hI in
theorem itS_W (j : ℕ) (hj : j < n) (G : Cont w) (k : ℕ) :
    (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j).W
        (lpWG O fP MP bP SpP C NP hNP q g G k (j + 1)) =
      lpWG O fP MP bP SpP C NP hNP q g G (k + 1) j := by
  funext r m
  unfold itS
  rw [dif_pos hj]
  show (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view bP SpP m)).bind
      (dkG bP SpP C (fun r' m' => ((lpWG O fP MP bP SpP C NP hNP q g G k (j + 1))
        (Flat.glS (g j) j r' m').1 (Flat.glS (g j) j r' m').2.1).map
          (Machine.appendOut (Flat.glS (g j) j r' m').2.2)) (q j) r m) = _
  simp only [lpWG]
  congr 2
  funext r' m'
  rw [glK_eq]
include hInP hInX hlen hn hst hgl hw hC hI in
theorem loop_chainW (G : Cont w) : ∀ i k, i + k = n →
    (PhS.chain (LI InP) (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI)
        i).W (lpWG O fP MP bP SpP C NP hNP q g G k i) =
      lpWG O fP MP bP SpP C NP hNP q g G (i + k) 0 := by
  intro i
  induction i with
  | zero => intro k _; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro k hik
    show (PhS.chain (LI InP) _ i).W ((itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl
      hw hC hI i).W (lpWG O fP MP bP SpP C NP hNP q g G k (i + 1))) = _
    rw [itS_W bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI i (by omega) G k,
      ih (k + 1) (by omega)]
    congr 1; omega
end loop
section circ
open PerfORAM.EmbedR
theorem apply_frame {W : Type} (g : OblivCircuit.Gate W) (S : ℕ → Prop) (hS : ∀ i, ¬ S (g.addr i))
    (ρ : Fin g.m) (m m' : ℕ → W) (h : ∀ a, ¬ S a → m a = m' a) :
    (∀ a, ¬ S a → g.apply m ρ a = g.apply m' ρ a) ∧ ∀ a, S a → g.apply m ρ a = m a := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold OblivCircuit.Gate.apply
    by_cases hex : ∃ i, g.addr i = a
    · simp only [dif_pos hex]
      have e : (fun i => m (g.addr i)) = fun i => m' (g.addr i) := funext fun i => h _ (hS i)
      rw [e]
    · simp only [dif_neg hex]; exact h a ha
  · unfold OblivCircuit.Gate.apply
    have hex : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => hS i (hi ▸ ha)
    simp only [dif_neg hex]
theorem run_frame {W : Type} (S : ℕ → Prop) : ∀ (c : OblivCircuit.Circuit W), (∀ g ∈ c, ∀ i, ¬ S (g.addr i)) →
    ∀ (t : OblivCircuit.Circuit.Tape c) (m m' : ℕ → W), (∀ a, ¬ S a → m a = m' a) →
      (∀ a, ¬ S a → OblivCircuit.Circuit.run c t m a = OblivCircuit.Circuit.run c t m' a) ∧
        ∀ a, S a → OblivCircuit.Circuit.run c t m a = m a
  | [], _, _, _, _, h => ⟨h, fun _ _ => rfl⟩
  | g :: c, hc, t, m, m', h => by
    have hg := apply_frame g S (hc g (by simp)) t.1 m m' h
    have ih := run_frame S c (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) t.2 _ _ hg.1
    refine ⟨ih.1, fun a ha => ?_⟩
    show OblivCircuit.Circuit.run c t.2 (g.apply m t.1) a = m a
    rw [ih.2 a ha, hg.2 a ha]
theorem run_ovl (bP SpP sbP : ℕ) (c : Circ w) (hc : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i))
    (t : OblivCircuit.Circuit.Tape c) (rP : Regs w 960) (mh mP : Mem w) :
    OblivCircuit.Circuit.run c t (ovl sbP rP (merge bP SpP mh mP)) =
      ovl sbP rP (merge bP SpP (OblivCircuit.Circuit.run c t mh) mP) := by
  have hfr := run_frame (PS bP SpP sbP) c hc t (ovl sbP rP (merge bP SpP mh mP)) mh (fun a ha => by
    unfold PS at ha; simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)])
  funext a
  by_cases ha : PS bP SpP sbP a
  · rw [hfr.2 a ha]
    unfold PS at ha
    simp only [ovl, merge]
    split_ifs <;> first | rfl | omega
  · rw [hfr.1 a ha]
    unfold PS at ha
    simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)]
theorem hiEq_setIdx {r r' : Regs w 1021} (h : PForm.HiEq r r') (k : ℕ) :
    PForm.HiEq (setIdx r k) (setIdx r' k) := by
  intro i hi
  simp only [setIdx, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · exact h i hi
end circ
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
theorem hi_prep (k : ℕ) {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    PForm.HiEq (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1))
      (setPh (CPhase.cpre (setLx (zW r' 990) 990)) (k + 1)) := by
  intro i hi
  simp only [setPh, CPhase.cpre, PerfORAM.EmbedR.setIdx, setLx, zW, ldW, Function.update_apply]
  split_ifs <;> first | rfl | exact h i hi
theorem r0_zW {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    R0 (setLx (zW r 990) 990) (setLx (zW r' 990) 990) := by
  intro i hi
  simp only [setLx, zW, ldW, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h i (by omega)
theorem bnx_hi (x x' : Regs w 1021) (h : R0 x x') : bnx x = bnx x' := by
  simp only [bnx]; rw [setIn_R0 (K := 1021) h]
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem inL_hi (k c : ℕ) (r r' : Regs w 1021) (h : PForm.HiEq r r') (hq : InL k c r) : InL k c r' := by
  obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
  exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_LE (md : Md) (n k c : ℕ) : QI a.baseP a.SpP a.sbP md (LoopEnd n (InL (w := w) k c)) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h c
    exact ⟨inL_hi k c r r' h hq.1, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_CE (md : Md) (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (CE k cc c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, e7⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2.1, e7 ▸ hq.2.2⟩
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section defs
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
variable {bP SpP sbP MP fP NP hNP} in
noncomputable def PFormD.cnt_eq {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md}
    {n n' : ℕ} (h : PFormD bP SpP sbP MP fP NP hNP S mi mo n) (e : n = n') :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n' :=
  ⟨h.V, h.ν, h.prog, by subst e; exact h.spec⟩
end defs
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hsel hdep hC hw hx hL hselL hret hS hQ hlay hnxt in
noncomputable def PFormD.ccall :
    PFormD bP SpP sbP MP fP NP hNP (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret
      hS hQ) .spl .spl 0 := by
  refine ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _,
    fun t => [PIns.up (ccU O c sb f nxt nxt2 t)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx'
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    refine ⟨?_, hz⟩
    simp only [ccU, Option.bind_some] at hx'
    unfold ccD at hx'
    split at hx'
    · simp at hx'
    · rename_i ri mi ti _
      split_ifs at hx' with hg
      swap
      · simp at hx'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, -, -⟩ := hx'
      show Qc (nxt2 _)
      rw [← rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
      exact hQ r m hr ri ti.length
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    show (ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f).map (appendOut t0) = _
    rw [rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
    unfold ccWG
    rw [Tape.run_tape, view_spl bP SpP sbP c sb hlay hJ.2, PMF.bind_map, PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    simp only [Function.comp, ccU, Option.bind_some]
    unfold ccD
    split
    · rename_i hd
      rw [hd]; simp only [Option.map_none]; exact PMF.pure_map _ _
    · rename_i ri mi ti hd
      rw [hd]
      dsimp only
      split_ifs with hg
      · simp only [Option.map_some, kern, inst]
        rw [PMF.map_comp, appendOut_appendOut, mem_after_spl bP SpP sbP c sb hlay hJ.2]
      · exact PMF.pure_map _ _
end ccall
end Headline.PForm
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
noncomputable def pfD_sLk (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLk a O hw fP c hCP hlL hIL) (.win e) (.win 0)
      (Dict.cnt (a.pL c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pL c) (InD 1 c) (inD_stab 1 c) _
    (one_le_w hw) hlL hCP hIL e
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 1 c _ r r' h hq)
noncomputable def pfD_sCall (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (c j : ℕ)
    (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w)
    (hlay : ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCall a O hw fC c j hC hj) .spl .spl 0 :=
  PFormD.ccall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (oramM a) O (sel a) (sel_spec a) (sel_dep a) _ _
    (cLev a c j) hC hw (a.csb j) (fC j) ldU svU _ _ _ _ _ _ hlay ldU_hi
end sat
section spill
open Headline.CCall
noncomputable def pfD_sSp (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sSp a O hw c) (.win e) .spl 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (.win e) .spl 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => ?_) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_spill a.baseP a.SpP a.sbP hdis e Access.spU (fun r r' h i hi => ?_) hJ, rfl⟩
  · have d := disp_hiEq h
    exact ⟨d.ph.symm.trans hq.1, by unfold lxOf; rw [← h lxR (by decide)]; exact hq.2.1,
      d.lv.symm.trans hq.2.2.1, ⟨fun hd => hq.2.2.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.2.2.2.2⟩⟩
  · simp only [Access.spU, Access.saveG, CCall.setPh, setLx, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
noncomputable def pfD_sRl (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sRl a O hw c) .spl (.win 0) 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP .spl (.win 0) 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 8 c 0 r r' h hq) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_reload a.baseP a.SpP a.sbP hdis Access.riU (fun r r' h i hi => ?_)
        (fun r i hi => Frame.riU_lo r i hi) hJ, rfl⟩
  have hD : getDS r = getDS r' := getDS_hi h
  have hn : Access.neOf r = Access.neOf r' := by
    simp only [Access.neOf, h Access.adR (by decide), h Access.opR (by decide), h Access.daR (by decide),
      h Access.anR (by decide)]
  simp only [Access.riU, setPc, setMd, CCall.setPh, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, hD, hn]
    split_ifs
    · rfl
    · simp only [Access.restoreG, Function.update_apply]
      split_ifs
      · exact h _ (by decide)
      · exact h _ (by decide)
      · exact h i hi
end spill
section mid
open Headline.Access Headline.CCall
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hlay in
noncomputable def pfD_sLev (j : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLev a O hw fC hLw hcC c j) .spl .spl 0 := by
  delta sLev
  exact PFormD.dite
    (fun hj => PFormD.dite
      (fun hf => PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P4 a c _ j) (lvU_hu a) (lvU_lo a))
        (pfD_sCall a O hw fP fC c j _ _ (hlay j hj)) (qi_P4 a c _ j))
      (fun _ => PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_I3 a c _ (j + 1)) (lvU_hu a) (lvU_lo a)))
    (fun _ => PFormD.bot _ _ _ _ _ _ _ _ _)
include hlay in
noncomputable def pfD_sLoop : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLoop a O hw fC hLw hcC c) .spl .spl 0 :=
  PFormD.comp _ _ _ _ _ _ _
    (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
      (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)
    (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P7 a c _) (lvU_hu a) (lvU_lo a)) (qi_I3 a c _ a.L)
noncomputable def PFormD.skip3 {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP (.win 3) Q)
    (hu : ∀ r r', HiEq r r' → (∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (PhS.skip N O P Q u hst hQ) (.win 3) (.win 3) 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 3) (.win 3) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    ⟨⟨hu _ _ hJ.1 fun i hi => hJ.2.1 i hi hi, fun i h1 h2 => by
      dsimp only; rw [hlo _ i (by omega), hlo _ i (by omega)]; exact hJ.2.1 i h1 h2,
      fun i h => by dsimp only; rw [hlo _ i h.2]; exact hJ.2.2.1 i h, hJ.2.2.2⟩, rfl⟩
include hdis in
noncomputable def pfD_sIn (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sIn a O hw fP c hCP hlI hII) (.win 0) (.win 0)
      (Dict.cnt (a.pI c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pI c) (InD 8 c) (inD_stab 8 c) _
    (one_le_w hw) hlI hCP hII 0 (qi_D a _ 8 c _)
include hdis hlay in
noncomputable def pfD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
      (.win 3) (.win 0) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP
      (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) (.win 3) (.win 0)
      (0 + (Dict.cnt (a.pL c) + (0 + (0 + (0 + (0 + (Dict.cnt (a.pI c) + 0))))))) := PFormD.comp _ _ _ _ _ _ _
    (PFormD.skip3 a O fP entU _ _ (qi_D a _ 1 c 0) entU_hu entU_lo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sLk a O hw fP c hCP hlL hIL hdis 3)
      (PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P2 a c _) lkU_hu (fun r i hi => Frame.lkU_lo r i (by omega)))
        (PFormD.comp _ _ _ _ _ _ _ (pfD_sSp a O hw fP c hdis 0)
          (PFormD.comp _ _ _ _ _ _ _ (pfD_sLoop a O hw fP fC hLw hcC c hlay)
            (PFormD.comp _ _ _ _ _ _ _ (pfD_sRl a O hw fP c hdis)
              (PFormD.comp _ _ _ _ _ _ _ (pfD_sIn a O hw fP c hdis hCP hlI hII)
                (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P9 a _ (c + 1)) finU_hu finU_lo)
                (qi_D a _ 8 c _))
              (qi_D a _ 8 c 0))
            (qi_P7 a c _))
          (qi_I3 a c _ 0))
        (qi_P2 a c _))
      (qi_D a _ 1 c _))
    (qi_D a _ 1 c 0)
  exact PFormD.cnt_eq h (by simp only [Nat.zero_add, Nat.add_zero])
end mid
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
section obs
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
abbrev PFormOE {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) (V : Type) (ν : PMF V)
    (prog : V → List (PIns (CS w) w)) : Prop :=
  (∀ v, cntQ (prog v) = n) ∧
    (∀ v y rP mP x' rP' mP' hs,
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (none, y) rP mP).support → x'.1 = none) ∧
    (∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      ∀ v x' rP' mP' hs rh' mh' t',
        some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).support →
        x'.1 = some (rh', mh', t') → Q (inst bP SpP sbP mo rh' mh' rP' mP').1 ∧ HZ SpP mP') ∧
    ∀ (β : Type) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)), OInv bP SpP sbP mo Q F →
      ∀ rh mh rP mP r m y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
        (S.W stopC r m).bind F =
          ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).bind
            (kernF bP SpP sbP mo F)
structure PFormOD {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) : Type 1 where
  V : Type
  ν : PMF V
  prog : V → List (PIns (CS w) w)
  spec : PFormOE bP SpP sbP MP fP NP hNP S mi mo n V ν prog
noncomputable def PFormD.obs {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {e e' n : ℕ}
    (hpf : PFormD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n) (hL : Lin S) :
    PFormOD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n := by
  refine ⟨hpf.V, hpf.ν, hpf.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hpf
  dsimp only
  refine ⟨hc, hd, hu, fun β F hF rh mh rP mP r m y hr hJ hz => ?_⟩
  obtain ⟨L, hLq, hLs, hLW⟩ := lin_stop hL r m hr
  rw [hLs]
  have hk : L.map (kapO sbP e') = ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y)
      rP mP).bind (kern bP SpP sbP (.win e') (kapC sbP e')) := by
    have h1 := hW (kapC sbP e') (kapC_jins bP SpP sbP e' Q) rh mh rP mP r m [] y hr hJ hz
    rw [appendOut_nil, PMF.map_id, hLW] at h1
    rw [← h1, PMF.map]
    congr 1; funext o; exact (bindOut_kapC sbP e' o).symm
  have hkern : ∀ v, ∀ o ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).support,
      (kern bP SpP sbP (.win e') (kapC sbP e') o).bind F = kernF bP SpP sbP (.win e') F o := by
    intro v o ho
    rcases o with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho rfl
      simp only [kern, kernF, kapC, PMF.pure_map, PMF.pure_bind, Machine.appendOut, Option.map_some,
        List.append_nil]
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      exact hF.2 rh' mh' rP' mP' _ _ t' ((jr_kap bP SpP sbP e').1 hj) z1 q1
  have hfac : L.bind F = L.bind (F ∘ kapO sbP e') := by
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r', m', t⟩
    · rfl
    have hm : kapO sbP e' (some (r', m', t)) ∈ (L.map (kapO sbP e')).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho, rfl⟩
    rw [hk, PMF.mem_support_bind_iff] at hm
    obtain ⟨v, -, hm⟩ := hm
    rw [PMF.mem_support_bind_iff] at hm
    obtain ⟨o2, ho2, hm⟩ := hm
    rcases o2 with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp [kern, kapO] at hm
    · simp [kern, kapO] at hm
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho2 rfl
      simp only [kern, kapC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
        Option.map_some, kapO, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hm
      obtain ⟨e1, e2, rfl⟩ := hm
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      have hk' := (jr_kap bP SpP sbP e').1 hj
      rw [← e1, ← e2] at hk'
      have hj' := (jr_kap bP SpP sbP e').2 hk'
      simp only [Function.comp, kapO, Option.map_some]
      rw [hF.2 rh' mh' rP' mP' _ _ t hj' z1 q1, hF.2 rh' mh' rP' mP' _ _ t hk' z1 q1]
  rw [hfac, ← PMF.bind_map, hk, PMF.bind_bind]
  congr 1; funext v
  rw [PMF.bind_bind]
  exact bind_congr_supp' _ _ _ (hkern v)
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sNo (c : ℕ) (hdue : a.due c = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sNo a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_P11 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def PFormD.skipM {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (mi mo : Md)
    (u : Regs w 1021 → Regs w 1021) (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP mo Q)
    (hJ : ∀ rh mh rP mP r m, JR a.baseP a.SpP a.sbP mi rh mh rP mP r m →
      JR a.baseP a.SpP a.sbP mo (u rh) mh rP mP (u r) m) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.PhS.skip N O P Q u hst hQ) mi mo 0 :=
  PFormD.det _ _ _ _ _ _ _ mi mo 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJr _ => ⟨hJ _ _ _ _ _ _ hJr, rfl⟩
noncomputable def pfD_sAns (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sAns a O hw c) (.win 0) (.win 2) 0 :=
  PFormD.skipM a O fP (.win 0) (.win 2) ansU _ _ (qi_halted a c) fun _ _ _ _ _ _ hJ => jr_ans a hJ
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue)
      (.win 3) (.win 2) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h := PFormD.comp _ _ _ _ _ _ _ (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sNo a O hw fP (c + 1) hdue) (pfD_sAns a O hw fP (c + 1)) (qi_P11 a _ _))
    (qi_P9 a _ (c + 1))
  exact PFormD.cnt_eq h (by simp only [Nat.add_zero])
end fin
end Headline.PRun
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
theorem cDs_lt (hP : 0 < P0) (c : ℕ) : cDs (due P0) c < P0 := by
  rw [cDs_eq hP]; exact Nat.mod_lt _ hP
end counter
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Frame Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
namespace IPar
variable (I : IPar w)
theorem nEs_mem (due : ℕ → Bool) (nE : ℕ → ℕ) (Q : ℕ → Prop) (h0 : Q 0) (h : ∀ c, Q (nE c)) :
    ∀ c, Q (nEs due nE c)
  | 0 => h0
  | c + 1 => by
    simp only [nEs]
    split_ifs
    · exact h _
    · exact nEs_mem due nE Q h0 h c
theorem hdis : I.toA.baseP + I.toA.SpP ≤ I.toA.sbP ∨ I.toA.sbP + 990 ≤ I.toA.baseP :=
  Or.inl (by show 0 + I.SpP ≤ I.SpP; omega)
theorem hlay : ∀ j < I.toA.L, ∀ x, ((I.toA.csb j ≤ x ∧ x < I.toA.csb j + 990) ∨
    (I.toA.cbase j ≤ x ∧ x < I.toA.cbase j + I.toA.cSp j)) →
    (x < I.toA.baseP ∨ I.toA.baseP + I.toA.SpP ≤ x) ∧ (x < I.toA.sbP ∨ I.toA.sbP + 960 ≤ x) := by
  intro j _ x hx
  have := I.cOff_ge j
  have e1 : I.toA.csb j = I.cOff j := rfl
  have e2 : I.toA.cbase j = I.cOff j + 990 := rfl
  have e3 : I.toA.baseP = 0 := rfl
  have e4 : I.toA.SpP = I.SpP := rfl
  have e5 : I.toA.sbP = I.SpP := rfl
  have e6 : I.zb = I.SpP + 990 := rfl
  rw [e1, e2] at hx; rw [e3, e4, e5]
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
theorem rlay (c : ℕ) (hK : 0 < I.K)
    (hg : ∀ cc ∈ [I.cA c, I.cB c, I.cC c], ∀ g ∈ cc, ∀ i, I.zb ≤ g.addr i) :
    PRun.RLay I.toA I.toR c := by
  have e6 : I.zb = I.SpP + 990 := rfl
  refine ⟨fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + j; omega), Or.inr (by show I.SpP + 990 ≤ I.zb + j; omega)⟩,
    fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + I.nX + j; omega),
      Or.inr (by show I.SpP + 990 ≤ I.zb + I.nX + j; omega)⟩, ?_, ?_, ?_, ?_⟩
  · intro g hgm i; have := hg _ (by simp; exact Or.inl rfl) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inl rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inr rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro x hx
    exact I.hlay (I.toR.tj c) (by show tgt I.K _ < I.K; unfold tgt; omega) x hx
      |>.imp id id
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.Fuel
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.XLoop Headline.Seg Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem fin_bound {α : Type} (S : Finset α) (g : ℕ → α) (hg : ∀ c, g c ∈ S) (h : α → ℕ) (c : ℕ) :
    h (g c) ≤ S.sum h :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hg c)
section gen
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (DL DI LB CA CBc CC FB : ℕ)
def accF0 : ℕ :=
  1 + DL + 1 + 991 + ((∑ j ∈ Finset.range a.L, (1 + (991 + (fC j + 1 + 991)))) + 1) + 991 + DI + 1
def rbF0 : ℕ :=
  1 + lfuel fP (qX (w := w) p.xa0) 0 p.nX 0 + 1 + 991 + (991 + CA) + 1 +
    (∑ j ∈ Finset.range a.L, (1 + (991 + (fE j + 1 + 0)))) + 1 + (991 + CBc) + 1 +
    (991 + (FB + 1 + 991)) + (991 + CC) + 1 + 991 + LB + 1
theorem sum_ite_le (L : ℕ) (b : ℕ → Bool) (X : ℕ → ℕ) (hX : ∀ j, 1 ≤ X j) :
    ∑ j ∈ Finset.range L, (if b j = true then X j else 1) ≤ ∑ j ∈ Finset.range L, X j :=
  Finset.sum_le_sum fun j _ => by have := hX j; split_ifs <;> omega
theorem accFam_k_le (hDL : ∀ c, dfuel 0 fP (a.pL c) ≤ DL) (hDI : ∀ c, dfuel 0 fP (a.pI c) ≤ DI)
    (hLB : ∀ c, lfuel fP (qB (w := w) p.bB) 0 (p.nB c + 1) 0 ≤ LB)
    (hCA : ∀ c, 2 * OblivCircuit.Circuit.cost (p.cA c) + 2 * (p.cA c).length ≤ CA)
    (hCB : ∀ c, 2 * OblivCircuit.Circuit.cost (p.cB c) + 2 * (p.cB c).length ≤ CBc)
    (hCC : ∀ c, 2 * OblivCircuit.Circuit.cost (p.cC c) + 2 * (p.cC c).length ≤ CC)
    (hFB : ∀ i, fB i ≤ FB) (c : ℕ) :
    (accFam a p O fP fB fE fC c).k ≤ accF0 a fC DL DI + 1 + rbF0 a p fP fE LB CA CBc CC FB + 1 := by
  have hS : ∀ (hw : 990 < 2 ^ w) (hLw : (withR a p).L < 2 ^ w)
      (hcC : ∀ j < (withR a p).L, (withR a p).cC j < 2 ^ w * 2 ^ w)
      (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : (withR a p).CP c < 2 ^ w * 2 ^ w)
      (hlL : ((withR a p).pL c).length < 2 ^ w) (hlI : ((withR a p).pI c).length < 2 ^ w)
      (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) ((withR a p).pL c) s)
      (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) ((withR a p).pI c) s),
      (accS (withR a p) O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).k ≤ accF0 a fC DL DI := by
    intro hw hLw hcC hc hCP hlL hlI hIL hII
    rw [accS_k]
    have := sum_ite_le (withR a p).L ((withR a p).full c) (fun j => 1 + (991 + (fC j + 1 + 991)))
      (fun _ => by omega)
    have e : ∑ j ∈ Finset.range (withR a p).L, (1 + (991 + (fC j + 1 + 991))) =
      ∑ j ∈ Finset.range a.L, (1 + (991 + (fC j + 1 + 991))) := rfl
    have : dfuel 0 fP ((withR a p).pL c) ≤ DL := hDL c
    have : dfuel 0 fP ((withR a p).pI c) ≤ DI := hDI c
    unfold accF0; omega
  unfold accFam
  split_ifs with h
  · unfold accX
    split_ifs with hd
    · rw [accR_k]
      have h1 := hS h.1.hw h.1.hLw h.1.hcC h.1.hc h.1.hCP h.1.hlL h.1.hlI h.1.hIL h.1.hII
      have h2 : (rbS a p O fP fB fE (c + 1) (h.2 hd)).k ≤ rbF0 a p fP fE LB CA CBc CC FB := by
        rw [rbS_k]
        have := sum_ite_le a.L (p.xl (c + 1)) (fun j => 1 + (991 + (fE j + 1 + 0))) (fun _ => by omega)
        have := hLB (c + 1); have := hCA (c + 1); have := hCB (c + 1); have := hCC (c + 1)
        have := hFB (p.tj (c + 1))
        unfold rbF0; omega
      omega
    · refine le_trans (le_of_eq (accF_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
      have h1 := hS h.1.hw h.1.hLw h.1.hcC h.1.hc h.1.hCP h.1.hlL h.1.hlI h.1.hIL h.1.hII
      omega
  · show 0 ≤ _; exact Nat.zero_le _
end gen
section inst
variable (I : IPar w) (fP : ℕ)
open Classical in
theorem pL_fin (SE : Finset ℕ) (hSE : ∀ c, I.nE c ∈ SE) (hP : 0 < I.P0) :
    ∃ S : Finset (List (LIns (DS w) w)), ∀ c, I.toA.pL c ∈ S := by
  refine ⟨((Finset.range I.P0) ×ˢ (insert 0 SE)).image fun x =>
    lookupP I.lv x.1 I.bB x.2 I.nbB, fun c => Finset.mem_image.2 ⟨(cDs (due I.P0) c,
      nEs (due I.P0) I.nE c), Finset.mem_product.2 ⟨Finset.mem_range.2 (cDs_lt hP c), ?_⟩, rfl⟩⟩
  exact IPar.nEs_mem _ _ (fun n => n ∈ insert 0 SE) (Finset.mem_insert_self _ _)
    (fun c => Finset.mem_insert_of_mem (hSE c)) c
open Classical in
theorem pI_fin (hP : 0 < I.P0) : ∃ S : Finset (List (LIns (DS w) w)), ∀ c, I.toA.pI c ∈ S :=
  ⟨(Finset.range I.P0).image fun x => insertP I.lv x, fun c =>
    Finset.mem_image.2 ⟨cDs (due I.P0) c, Finset.mem_range.2 (cDs_lt hP c), rfl⟩⟩
theorem inst_fuel (SE : Finset ℕ) (hSE : ∀ c, I.nE c ∈ SE) (hP : 0 < I.P0) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
    (CA CBc CC FB : ℕ)
    (hCA : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cA c) + 2 * (I.cA c).length ≤ CA)
    (hCB : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cB c) + 2 * (I.cB c).length ≤ CBc)
    (hCC : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cC c) + 2 * (I.cC c).length ≤ CC)
    (hFB : ∀ i, fB i ≤ FB) :
    ∃ fuel : ℕ, ∀ (O : Oracle w) (c : ℕ), (accFam I.toA I.toR O fP fB fE fC c).k + 1 ≤ fuel := by
  obtain ⟨SL, hSL⟩ := pL_fin I SE hSE hP
  obtain ⟨SI, hSI⟩ := pI_fin I hP
  let LBf : ℕ → ℕ := fun n => lfuel fP (qB (w := w) I.bB) 0 (3 * n + 1) 0
  refine ⟨accF0 I.toA fC (SL.sum (dfuel 0 fP)) (SI.sum (dfuel 0 fP)) + 1 +
    rbF0 I.toA I.toR fP fE (SE.sum LBf) CA CBc CC FB + 1 + 1, fun O c => ?_⟩
  have := accFam_k_le I.toA I.toR O fP fB fE fC (SL.sum (dfuel 0 fP)) (SI.sum (dfuel 0 fP))
    (SE.sum LBf) CA CBc CC FB (fun c => fin_bound SL _ hSL _ c) (fun c => fin_bound SI _ hSI _ c)
    (fun c => fin_bound SE I.nE hSE LBf c) hCA hCB hCC hFB c
  omega
end inst
end Headline.Fuel
end
section
set_option autoImplicit false
namespace Headline.IRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Frame Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst Headline.Fuel
variable {w : ℕ} (I : IPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
theorem inst_realRun_ge (SE : Finset ℕ) (hSE : ∀ c, I.nE c ∈ SE) (hP : 0 < I.P0) (CA CBc CC FB : ℕ)
    (hCA : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cA c) + 2 * (I.cA c).length ≤ CA)
    (hCB : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cB c) + 2 * (I.cB c).length ≤ CBc)
    (hCC : ∀ c, 2 * OblivCircuit.Circuit.cost (I.cC c) + 2 * (I.cC c).length ≤ CC)
    (hFB : ∀ i, fB i ≤ FB) :
    ∃ fuel : ℕ, ∀ (O : Oracle w) {NL : ℕ} (A : Adversary w NL), NL ≤ 2 ^ w - 1 → ∀ (T : ℕ) (m : Mem w),
      CombX.CallGe.LeS
        (mrun (oramM (withR I.toA I.toR)) O (accFam I.toA I.toR O fP fB fE fC) A T 0
          (fun _ => Word.zero w) m [])
        (realRun (oramM (withR I.toA I.toR)) fuel O A T (fun _ => Word.zero w) m []) := by
  obtain ⟨fuel, hf⟩ := inst_fuel I fP SE hSE hP fB fE fC CA CBc CC FB hCA hCB hCC hFB
  exact ⟨fuel, fun O NL A hNL T m => oram_realRun_ge I.toA I.toR O fP fB fE fC A hNL fuel (hf O) T m⟩
end Headline.IRun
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
theorem cA_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, I.zb ≤ g.addr i := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · unfold aD2 at h1; omega
    · have := (vAI_bound I nT n2 m₁ m₂ c b hb).1; omega
  · rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · unfold aW1 aD2 at h1; omega
    · unfold aD1 aW1 aD2 at h1; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb; omega
theorem cB_addr (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cB c, ∀ i, aD1 I n2 m₁ m₂ ≤ g.addr i := by
  rw [cB_eq]
  intro g hg i
  have hL := bsl hC h c
  have hcb : ∀ i, aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase i :=
    cbase_ge I nT n2 m₁ m₂ hC
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  rcases CircBS.addr_cBs _ _ _ _ _ _ _ _ _ _ _ _ hL.hS hL.hnT hL.hrz hL.hTs g hg i with ⟨j, h1, -⟩ | h1 | h1 | h1
  · revert h1
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [CircBS.blk_zero]; intro h1; exact h1
    · simp only [CircBS.blk_succ]; intro h1
      have hle : aD1 I n2 m₁ m₂ ≤ aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) := by omega
      exact hle.trans ((hcb _).trans h1)
  · omega
  · omega
  · have := hcb ((mkI I nT n2 m₁ m₂ hC).toR.tj c); omega
theorem cC_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cC c, ∀ i, I.zb ≤ g.addr i := by
  rw [cC_eq]
  intro g hg i
  have hq := cbase_ge I nT n2 m₁ m₂ hC ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e] at hg
  rcases CircC.addr_cCc _ _ _ _ _ _ _ g hg i with h1 | h1 | h1
  · omega
  · unfold aD2 at h1; omega
  · unfold aQb aWb aD1 aW1 aD2 at hq; omega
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
theorem fuel_bounds (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).cA c) + 2 * ((mkI I nT n2 m₁ m₂ hC).cA c).length ≤
        4 * fA I n2 m₁ m₂ ∧
      2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).cB c) + 2 * ((mkI I nT n2 m₁ m₂ hC).cB c).length ≤
        4 * fB I nT n2 m₁ m₂ ∧
      2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).cC c) + 2 * ((mkI I nT n2 m₁ m₂ hC).cC c).length ≤
        4 * fC n2 m₁ m₂ := by
  show 2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).toR.cA c) + 2 * ((mkI I nT n2 m₁ m₂ hC).toR.cA c).length ≤
        4 * fA I n2 m₁ m₂ ∧
      2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).toR.cB c) + 2 * ((mkI I nT n2 m₁ m₂ hC).toR.cB c).length ≤
        4 * fB I nT n2 m₁ m₂ ∧
      2 * OblivCircuit.Circuit.cost ((mkI I nT n2 m₁ m₂ hC).toR.cC c) + 2 * ((mkI I nT n2 m₁ m₂ hC).toR.cC c).length ≤
        4 * fC n2 m₁ m₂
  obtain ⟨-, -, a3, a4⟩ := cA_props I nT n2 m₁ m₂ hC c
  obtain ⟨⟨-, -, b3⟩, b4⟩ := cB_props I nT n2 m₁ m₂ hC h c
  obtain ⟨-, -, c3, c4⟩ := cC_props I nT n2 m₁ m₂ hC c
  have := CkPos.length_le_cost _ a3; have := CkPos.length_le_cost _ b3; have := CkPos.length_le_cost _ c3
  refine ⟨?_, ?_, ?_⟩ <;> omega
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
theorem sec : StatSecure (NPv N lam) (MPv hC h) (fPv hC h) (fun _ => 0) :=
  (Classical.choose_spec (Classical.choose_spec (pex (N := N) (lam := lam) hC h))).2.1
theorem hard_realRun_ge (fB fE fC : ℕ → ℕ) (FB : ℕ) (hFB : ∀ i, fB i ≤ FB) :
    ∃ fuel : ℕ, ∀ (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL), NL ≤ 2 ^ w - 1 → ∀ (T : ℕ) (m : Mem w),
      CombX.CallGe.LeS
        (Rebuild.mrun (Access.oramM (Rebuild.withR (hI hX hC h CP CX CB cCL cCE cCB).toA
          (hI hX hC h CP CX CB cCL cCE cCB).toR)) O
          (Rebuild.accFam (hI hX hC h CP CX CB cCL cCE cCB).toA (hI hX hC h CP CX CB cCL cCE cCB).toR O
            (fPv hC h) fB fE fC) A T 0 (fun _ => Word.zero w) m [])
        (realRun (Access.oramM (Rebuild.withR (hI hX hC h CP CX CB cCL cCE cCB).toA
          (hI hX hC h CP CX CB cCL cCE cCB).toR)) fuel O A T (fun _ => Word.zero w) m []) := by
  exact IRun.inst_realRun_ge (hI hX hC h CP CX CB cCL cCE cCB) (fPv hC h) fB fE fC {EE N lam}
    (fun _ => Finset.mem_singleton_self _) (Nat.two_pow_pos _) _ _ _ FB
    (fun c => (fuel_bounds hC (rhy hX hC h CP CX CB cCL cCE cCB) c).1)
    (fun c => (fuel_bounds hC (rhy hX hC h CP CX CB cCL cCE cCB) c).2.1)
    (fun c => (fuel_bounds hC (rhy hX hC h CP CX CB cCL cCE cCB) c).2.2) hFB
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section run
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem fBv_le (i : ℕ) : fBv hX h i ≤ ∑ j ∈ Finset.range (KK N lam), fCv hX h j := by
  unfold fBv; split_ifs with hi
  · exact Finset.single_le_sum (f := fCv hX h) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  · exact Nat.zero_le _
theorem hard_realRun_ge' :
    ∃ fuel : ℕ, ∀ (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL), NL ≤ 2 ^ w - 1 → ∀ (T : ℕ) (m : Mem w),
      CombX.CallGe.LeS
        (mrun (Access.oramM (withR (hJ hX hC h).toA (hJ hX hC h).toR)) O
          (accFam (hJ hX hC h).toA (hJ hX hC h).toR O (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h))
          A T 0 (fun _ => Word.zero w) m [])
        (realRun (Access.oramM (withR (hJ hX hC h).toA (hJ hX hC h).toR)) fuel O A T
          (fun _ => Word.zero w) m []) :=
  hard_realRun_ge hX hC h _ _ _ _ _ _ (fBv hX h) (fCv hX h) (fCv hX h) _ (fBv_le hX h)
end run
end Headline.HBud
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PGuard
open OblivRAM OblivRAMLib
variable {w K N : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem oram_rand_shared' {M : Machine w K} {fuel : ℕ} (hQ : Headline.Restrict.NoQuery M)
    (hsec : StatSecure N M fuel (fun _ => 0)) :
    ∃ Sim : ℕ → PMF (List Trace),
      (∀ (A : Adversary w N) (T : ℕ), Close (realExp M fuel A T) (idealExp Sim A T) 0) ∧
      ∀ {R β : Type} (μ : Oracle w → PMF R) (a : Oracle w → R → Adversary w N)
        (k : Oracle w → R → Option (Hist w) → PMF β) (T : ℕ),
        ((PMF.uniformOfFintype (Oracle w)).bind fun O => (μ O).bind fun ρ =>
            (realRun M fuel O (a O ρ) T (fun _ => Word.zero w) (fun _ => Word.zero w) []).bind (k O ρ)) =
          ((PMF.uniformOfFintype (Oracle w)).bind fun O => (μ O).bind fun ρ =>
            (idealExp Sim (a O ρ) T).bind (k O ρ)) := by
  obtain ⟨Sim, hS⟩ := hsec
  refine ⟨Sim, hS, fun μ a k T => ?_⟩
  congr 1; funext O; congr 1; funext ρ
  rw [Headline.RandOram.realRun_eq_realExp hQ, close_zero_eq (hS (a O ρ) T)]
end Headline.PGuard
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sReb (c : ℕ) (hdue : a.due c = true) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sReb a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_ph10 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def pfD_sEntR (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sEntR a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) r10U _ _ (qi_L0 a _ 12 c) hm_r10U.1 hm_r10U.2
noncomputable def pfD_sXe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_Z a _ 13 c) ((hm_setLx 0).comp (hm_setPh 13)).1
    ((hm_setLx 0).comp (hm_setPh 13)).2
noncomputable def pfD_sSpR (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sSpR a p O hw c) (.win 0) .spl 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 0) .spl 991 _ _ _ (qi_Z a _ 14 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_spill a.baseP a.SpP a.sbP hdis 0 spR hm_spR.1 hJ, rfl⟩
noncomputable def pfD_sZP (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sZP a p O hw c) .spl (.win 0) 0 :=
  PFormD.det _ _ _ _ _ _ _ .spl (.win 0) 991 _ _ _ (qi_L0 a _ 27 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_reload a.baseP a.SpP a.sbP hdis bI hm_bI.1 hm_bI.2 hJ, rfl⟩
noncomputable def pfD_sCEnd (md : Md) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → (oramM (withR a p)).step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) (hQI : QI a.baseP a.SpP a.sbP md Q) (hnx : HiMap nx) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCEnd _ O k cf c nx Q hs hQ) md md 0 :=
  PFormD.skip _ _ _ _ _ _ _ md nx _ _ hQI hnx.1 hnx.2
noncomputable def pfD_sCAe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCAe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 15 p.cA c _ _ _ _ (qi_I16 a _ c 0)
    ((hm_setLv 0).comp ((hm_setLx 0).comp (hm_setPh 16)))
noncomputable def pfD_sCBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCBe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 20 p.cB c _ _ _ _ (qi_Z a _ 21 c) ((hm_setLx 0).comp (hm_setPh 21))
noncomputable def pfD_sCCe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCCe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 25 p.cC c _ _ _ _ (qi_Z a _ 26 c) ((hm_setLx 0).comp (hm_setPh 26))
noncomputable def pfD_sBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_P11' a _ c) (hm_setPh 11).1 (hm_setPh 11).2
end rpf
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section gen
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021}
  {O : Oracle w}
noncomputable def PFormD.congr {P Q P' Q' : Regs w 1021 → Prop} {S : PhS N O P Q} {S' : PhS N O P' Q'}
    {mi mo : Md} {n : ℕ} (hP : ∀ r, P r → P' r) (hQ : ∀ r, Q' r → Q r)
    (h : ∀ G r m, P r → S.W G r m = S'.W G r m) (hS : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n := by
  refine ⟨hS.V, hS.ν, hS.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hS
  dsimp only
  refine ⟨hc, hd, fun rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h1 h2 => ?_,
    fun G hG rh mh rP mP r m t0 y hr hJ hz => ?_⟩
  · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m t0 y (hP r hr) hJ hz v x' rP' mP' hs rh' mh' t' h1 h2
    exact ⟨hQ _ q1, z1⟩
  · rw [h G r m hr]
    exact hW G (fun rh mh rP mP r m hq => hG rh mh rP mP r m (hQ r hq)) rh mh rP mP r m t0 y (hP r hr)
      hJ hz
noncomputable def PFormD.chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ)
    (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, PFormD bP SpP sbP MP fP NP hNP (PhS.chain I s k) md md (∑ j ∈ Finset.range k, n j)
  | 0 => PFormD.idS bP SpP sbP MP fP NP hNP md (hI 0)
  | k + 1 => PFormD.cnt_eq (PFormD.comp bP SpP sbP MP fP NP hNP (PFormD.chainN I s md hI n h k) (h k) (hI k))
      (Finset.sum_range_succ n k).symm
end gen
section glue
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
noncomputable def PFormD.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w) (j : ℕ)
    (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1)
    (hQI : QI bP SpP sbP (.win 0) Q) (hg : GAv bP SpP sbP g) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.glue N O P Q g j hs hQ) (.win 0) (.win 0) 0 :=
  PFormD.det bP SpP sbP MP fP NP hNP (.win 0) (.win 0) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    jr_glue bP SpP sbP g j hg hJ
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hdis hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def PFormD.loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    PFormD bP SpP sbP MP fP NP hNP
      (PhS.loop N O fP MP bP SpP C NP hNP q g n InP hInP hInX hlen hn hst hgl hw hC hI) (.win 0) (.win 0)
      (∑ j ∈ Finset.range n, Dict.cnt (q j)) := by
  have hLI : ∀ j, QI bP SpP sbP (.win 0) (LI InP j) := fun j =>
    qi_hi _ _ _ _ _ fun r r' h hq => by
      obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
      exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩
  have hit : ∀ j, PFormD bP SpP sbP MP fP NP hNP
      (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j) (.win 0) (.win 0)
      (if j < n then Dict.cnt (q j) else 0) := by
    intro j
    delta itS
    refine PFormD.dite (fun hj => ?_) (fun hj => ?_)
    · have h := PFormD.comp bP SpP sbP MP fP NP hNP
        (PFormD.dop bP SpP sbP MP fP NP hNP hdis C (q j) (fun r => InP r ∧ lxOf r = j)
          (inDj_stab InP hInP j) (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj) 0
          (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩))
        (PFormD.glue bP SpP sbP MP fP NP hNP N O _ _ (g j) j
          (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
          (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h) (hLI (j + 1)) (hG j hj))
        (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩)
      exact PFormD.cnt_eq h (by rw [if_pos hj]; rfl)
    · exact PFormD.cnt_eq (PFormD.bot bP SpP sbP MP fP NP hNP _ _) (by rw [if_neg hj])
  have hch0 := PFormD.chainN bP SpP sbP MP fP NP hNP (LI InP) _ (.win 0) hLI _ hit n
  have hs : (∑ j ∈ Finset.range n, if j < n then Dict.cnt (q j) else 0) =
      ∑ j ∈ Finset.range n, Dict.cnt (q j) :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
  have hch := PFormD.cnt_eq hch0 hs
  refine PFormD.congr bP SpP sbP MP fP NP hNP (fun r h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun r h => ⟨h.1.1, h.1.2, h.2⟩) (fun G r m _ => ?_) hch
  have e := loop_chainW bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI G n 0
    (Nat.add_zero n)
  rw [Nat.add_zero] at e
  show lpWG O fP MP bP SpP C NP hNP q g G n 0 r m = _
  rw [← e]
  rfl
end loop
section circ
open PerfORAM.EmbedR
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
noncomputable def PFormD.circ (P Q : Regs w 1021 → Prop) (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length))
    (hdJ : ∀ rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      PForm.HiEq (d r m).1 (d rh mh).1 ∧ (d r m).2 = (d rh mh).2)
    (hgate : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i)) (hQI : QI bP SpP sbP .spl Q) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.circ N O P Q c Qc hQc hM hlen hk hm h2k kpre d hd hdQ hQ) .spl .spl 0 := by
  let dt : OblivCircuit.Circuit.Tape c → Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace :=
    fun t r m => (setIdx (d r m).1 c.length, OblivCircuit.Circuit.run c t m, (d r m).2 ++ circTrace c)
  have hJt : ∀ t rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      JR bP SpP sbP .spl (dt t rh mh).1 (dt t rh mh).2.1 rP mP (dt t r m).1 (dt t r m).2.1 := by
    intro t rh mh rP mP r m hr hJ
    refine ⟨hiEq_setIdx (hdJ _ _ _ _ _ _ hr hJ).1 _, ?_⟩
    show OblivCircuit.Circuit.run c t m = _
    rw [hJ.2]
    exact run_ovl bP SpP sbP c hgate t rP mh mP
  refine ⟨OblivCircuit.Circuit.Tape c, PMF.uniformOfFintype _, fun t => [PIns.up (detU (dt t))],
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJr hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    simp only [detU, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨hQI _ _ _ _ _ _ (hJt v rh mh rP mP r m hr hJr) (hQ r m hr), hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJr hz
    show ((PMF.uniformOfFintype _).bind fun t => (G (setIdx (d r m).1 c.length)
      (OblivCircuit.Circuit.run c t m)).map (Machine.appendOut ((d r m).2 ++ circTrace c))).map
        (appendOut t0) = _
    rw [PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    have e := hG _ _ _ _ _ _ (hQ r m hr) (hJt t rh mh rP mP r m hr hJr) hz
    simp only [dt] at e
    rw [e, PMF.map_comp, appendOut_appendOut, (hdJ _ _ _ _ _ _ hr hJr).2]
    rfl
end circ
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis in
noncomputable def pfD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXl a p O hw fP c hnX hCX) (.win 0) (.win 0)
      (∑ j ∈ Finset.range p.nX, Dict.cnt (qX (w := w) p.xa0 j)) := by
  delta sXl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 12 c) fun j hj => hxo j hj
include hdis in
noncomputable def pfD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBl a p O hw fP c hnB hCB) (.win 0) (.win 0)
      (∑ j ∈ Finset.range (p.nB c + 1), Dict.cnt (qB (w := w) p.bB j)) := by
  delta sBl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 27 c) fun j hj => hsr j hj
noncomputable def pfD_sCirc (N : Machine w 1021) (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w)
    (c : ℕ) (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) (hgate : ∀ g ∈ cf c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCirc N O hw k hk cf c hz hcs hcc) .spl .spl 0 := by
  delta sCirc
  exact PFormD.circ a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP N O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨hi_prep k hJ.1, rfl⟩) hgate (qi_CE a .spl (k + 1) (cf c) c)
noncomputable def pfD_sCA (c : ℕ) (hcc : COk (p.cA c)) (hg : ∀ g ∈ p.cA c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCA a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 14 _ p.cA c _ _ hcc hg
noncomputable def pfD_sCB (c : ℕ) (hcc : COk (p.cB c)) (hg : ∀ g ∈ p.cB c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCB a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 19 _ p.cB c _ _ hcc hg
noncomputable def pfD_sCC (c : ℕ) (hcc : COk (p.cC c)) (hg : ∀ g ∈ p.cC c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCC a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 24 _ p.cC c _ _ hcc hg
noncomputable def pfD_sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w)
    (hl : ∀ x, ((a.csb (p.tj c) ≤ x ∧ x < a.csb (p.tj c) + 990) ∨
      (a.cbase (p.tj c) ≤ x ∧ x < a.cbase (p.tj c) + a.cSp (p.tj c))) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBld a p O hw fB c hC) .spl .spl 0 := by
  delta sBld PhS.bcall
  refine PFormD.pcall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP _ _ _ _ O _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨bnx_hi _ _ (r0_zW hJ.1), rfl, hJ.2⟩)
    (fun rP mh mP => view_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl)
    (fun X mh rP mP mi => ?_)
  simp only [Prod.mk.injEq, true_and, and_true]
  exact mem_after_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl X mi
end rpf
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (rbS a p O fP fB fE c H) (.win 0) (.win 0) (nRb p c) := by
  have hw := H.hw
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _ (pfD_sEntR a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXl a p O hw fP hdis c H.hnX H.hCX HL.xo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sSpR a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCA a p O hw fP c H.hA HL.gA)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCAe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (PFormD.chain _ _ _ _ _ _ _ (I16 c) _ .spl (fun j => qi_I16 a _ c j)
        (pfD_sLevX a p O hw fP hlay fE H.hLw H.hcCE c) a.L)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXEnd a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCB a p O hw fP c H.hB HL.gB)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCBe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBld a p O hw fP fB c H.hcCB HL.tj)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCC a p O hw fP c H.hC HL.gC)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCCe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sZP a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBl a p O hw fP hdis c H.hnB H.hCB HL.sr)
      (pfD_sBe a p O hw fP c) (qi_LE a _ _ 27 c))
      (qi_L0 a _ 27 c)) (qi_Z a _ 26 c)) (qi_CE a _ 25 _ c)) (qi_Z a _ 24 c)) (qi_Z a _ 21 c))
      (qi_CE a _ 20 _ c)) (qi_Z a _ 19 c)) (qi_I16 a _ c a.L)) (qi_I16 a _ c 0)) (qi_CE a _ 15 _ c))
      (qi_Z a _ 14 c)) (qi_Z a _ 13 c)) (qi_LE a _ _ 12 c)) (qi_L0 a _ 12 c)) ?_
  unfold nRb
  omega
include hdis hlay in
noncomputable def pfD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accR a p O fP fB fE fC c H Hr hdue) (.win 3) (.win 2)
      (Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + nRb p (c + 1)) := by
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _
    (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sReb (withR a p) O H.hw fP (c + 1) hdue)
      (PFormD.comp _ _ _ _ _ _ _ (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
        (pfD_sAns (withR a p) O H.hw fP (c + 1)) (qi_P11' a _ (c + 1)))
      (qi_R10 a _ (c + 1))) (qi_P9 (withR a p) _ (c + 1))) ?_
  dsimp only [withR]
  omega
end whole
section fam
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
variable (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
include hdis hlay HL in
noncomputable def pfD_accFam (O : Oracle w) (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) := by
  delta accFam
  refine PFormD.dite (fun h => ?_) (fun h => ?_)
  · delta accX
    refine PFormD.dite (fun hd => ?_) (fun hd => ?_)
    · exact PFormD.cnt_eq (pfD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd))
        (by unfold nR; rw [if_pos h, if_pos hd])
    · exact PFormD.cnt_eq (pfD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP
        h.1.hlL h.1.hlI h.1.hIL h.1.hII _) (by unfold nR; rw [if_pos h, if_neg hd]; dsimp only [withR]; omega)
  · exact PFormD.cnt_eq (PFormD.bot _ _ _ _ _ _ _ _ _) (by unfold nR; rw [if_neg h])
include hdis hlay HL in
noncomputable def pfoD_accFam (O : Oracle w) (c : ℕ) :
    PFormOD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) :=
  PFormD.obs _ _ _ _ _ _ _ (pfD_accFam a p fP fB fE fC hdis hlay HL O c) (lin_accFam a p O fP fB fE fC c)
end fam
end Headline.PRun
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ} {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
  {N : Machine w 1021} {O : Oracle w}
theorem PFormD.dite_neg {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (h : ¬c) :
    @PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2 =
      PFormD.ofEq (dif_neg h) (d2 h) := dif_neg h
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PProc Headline.PForm Headline.Seg Headline.Access Headline.Rebuild
variable {w : ℕ}
section topE
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1) (n : ℕ → ℕ)
include hNL in
theorem pf_mrunE (O : Oracle w) (S : ∀ c, PhS N O (P0 c) (Halted (c + 1)))
    (hS : ∀ c, PFormOD bP SpP sbP MP fP NP hNP (S c) (.win 3) (.win 2) (n c)) (hLin : ∀ c, Lin (S c))
    (T : ℕ) :
    mrun N O S A T 0 (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
      (muT (fun c => (hS c).ν) T 0).bind fun v =>
        (qexec MP O fP NP hNP (progM (fun c => (hS c).prog) A T 0 v) s0 (fun _ => Word.zero w)
          (fun _ => Word.zero w)).bind kM :=
  pf_mrun_aux bP SpP sbP MP fP NP hNP N O S A hNL (V := fun c => (hS c).V) (fun c => (hS c).ν)
    (fun c => (hS c).prog) (fun c => (hS c).spec.2.1) (fun c => (hS c).spec.2.2.1)
    (fun c => (hS c).spec.2.2.2) hLin T 0 [] _ _ _ _ _ _ [] _ start_zero (jr_zero bP SpP sbP 2)
    (fun _ _ => rfl)
theorem cntQ_progME {V : ℕ → Type} (prog : ∀ c, V c → List (PIns (CS w) w))
    (hc : ∀ c v, cntQ (prog c v) = n c) (T : ℕ) (v : VT V T 0) :
    cntQ (progM prog A T 0 v) = ∑ i ∈ Finset.range T, n i := by
  rw [cntQ_progM prog A n hc]; simp only [Nat.zero_add]
include hNL in
theorem mrun_realRunE (O : Oracle w) (S : ∀ c, PhS N O (P0 c) (Halted (c + 1)))
    (hS : ∀ c, PFormOD bP SpP sbP MP fP NP hNP (S c) (.win 3) (.win 2) (n c)) (hLin : ∀ c, Lin (S c))
    (T : ℕ) :
    mrun N O S A T 0 (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
      (muT (fun c => (hS c).ν) T 0).bind fun v =>
        (realRun MP fP O (qadv NP hNP (progM (fun c => (hS c).prog) A T 0 v) s0) (∑ i ∈ Finset.range T, n i)
          (fun _ => Word.zero w) (fun _ => Word.zero w) []).bind
            fun oh => kS (oh.map fun hs => ((qaexec (progM (fun c => (hS c).prog) A T 0 v) s0 hs).1, hs)) := by
  rw [pf_mrunE bP SpP sbP MP fP NP hNP N A hNL n O S hS hLin T]
  congr 1; funext v
  rw [← cntQ_progME A n (fun c => (hS c).prog) (fun c => (hS c).spec.1) T v]
  exact qexec_kernel MP O fP NP hNP _ s0 _ _ kS
attribute [local instance] OptCompactLib.instInhabitedWord in
include hNL in
theorem mrun_idealE (hQ : Headline.Restrict.NoQuery MP) (hsec : StatSecure NP MP fP (fun _ => 0))
    (S : ∀ O : Oracle w, ∀ c, PhS N O (P0 c) (Halted (c + 1)))
    (hS : ∀ O c, PFormOD bP SpP sbP MP fP NP hNP (S O c) (.win 3) (.win 2) (n c))
    (hLin : ∀ O c, Lin (S O c)) :
    ∃ Sim : ℕ → PMF (List Trace),
      (∀ (B : Adversary w NP) (T : ℕ), Close (realExp MP fP B T) (idealExp Sim B T) 0) ∧
      ∀ T, ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            mrun N O (S O) A T 0 (fun _ => Word.zero w) (fun _ => Word.zero w) []) =
          ((PMF.uniformOfFintype (Oracle w)).bind fun O => (muT (fun c => (hS O c).ν) T 0).bind fun v =>
            (idealExp Sim (qadv NP hNP (progM (fun c => (hS O c).prog) A T 0 v) s0)
              (∑ i ∈ Finset.range T, n i)).bind
              fun oh => kS (oh.map fun hs => ((qaexec (progM (fun c => (hS O c).prog) A T 0 v) s0 hs).1, hs))) := by
  obtain ⟨Sim, hSS, hSim⟩ := Headline.PGuard.oram_rand_shared' hQ hsec
  refine ⟨Sim, hSS, fun T => ?_⟩
  have h := hSim (R := Σ O : Oracle w, VT (fun c => (hS O c).V) T 0)
    (fun O => (muT (fun c => (hS O c).ν) T 0).map fun v => ⟨O, v⟩)
    (fun _ ρ => qadv NP hNP (progM (fun c => (hS ρ.1 c).prog) A T 0 ρ.2) s0)
    (fun _ ρ oh => kS (oh.map fun hs => ((qaexec (progM (fun c => (hS ρ.1 c).prog) A T 0 ρ.2) s0 hs).1, hs)))
    (∑ i ∈ Finset.range T, n i)
  simp only [PMF.bind_map] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; funext O
    rw [mrun_realRunE bP SpP sbP MP fP NP hNP N A hNL n O (S O) (hS O) (hLin O) T]
    rfl
  · rfl
end topE
section famE
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
noncomputable def VAcc (O : Oracle w) (c : ℕ) : Type := (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).V
noncomputable def νAcc (O : Oracle w) (c : ℕ) : PMF (VAcc a p fP fB fE fC hdis hlay HL O c) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).ν
noncomputable def progAcc (O : Oracle w) (c : ℕ) :
    VAcc a p fP fB fE fC hdis hlay HL O c → List (PIns (CS w) w) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).prog
attribute [local instance] OptCompactLib.instInhabitedWord in
include hdis hlay HL in
theorem oram_idealE (hQ : Headline.Restrict.NoQuery a.MP) (hsec : StatSecure a.NP a.MP fP (fun _ => 0))
    {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1) :
    ∃ Sim : ℕ → PMF (List Trace),
      (∀ (B : Adversary w a.NP) (T : ℕ), Close (realExp a.MP fP B T) (idealExp Sim B T) 0) ∧
      ∀ T, ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            mrun (oramM (withR a p)) O (accFam a p O fP fB fE fC) A T 0 (fun _ => Word.zero w)
              (fun _ => Word.zero w) []) =
          ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (muT (νAcc a p fP fB fE fC hdis hlay HL O) T 0).bind fun v =>
              (idealExp Sim (qadv a.NP a.hNP (progM (progAcc a p fP fB fE fC hdis hlay HL O) A T 0 v) s0)
                (∑ i ∈ Finset.range T, nR a p i)).bind
                fun oh => kS (oh.map fun hs =>
                  ((qaexec (progM (progAcc a p fP fB fE fC hdis hlay HL O) A T 0 v) s0 hs).1, hs))) :=
  mrun_idealE a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (oramM (withR a p)) A hNL (nR a p) hQ hsec
    (fun O => accFam a p O fP fB fE fC) (fun O c => pfoD_accFam a p fP fB fE fC hdis hlay HL O c)
    (fun O c => lin_accFam a p O fP fB fE fC c)
end famE
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.WIdeal
open OblivRAM Headline.Dict Headline.PExec Headline.PProc
variable {w : ℕ}
section ievl
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_len : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ),
    (ievl NP hNP p s D S i).2.2.1.length = cntQ p := by
  intro p
  induction p with
  | nil => intro s D S i; rfl
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => exact ih _ D S i
    | acc q u => simp only [ievl, List.length_cons, cntQ, ih]
theorem qaexec_ievl : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ),
    qaexec p s (ievl NP hNP p s D S i).2.2.1 = ((ievl NP hNP p s D S i).1, (ievl NP hNP p s D S i).2.2.2) := by
  intro p
  induction p with
  | nil => intro s D S i; rfl
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => exact ih _ D S i
    | acc q u =>
      simp only [ievl, qaexec, List.headD_cons, List.tail_cons]
      rw [ih]
theorem take_succ_headD (h : Hist w) (k : ℕ) (d : Word w × Trace) :
    (h.take (k + 1)).headD d = h.headD d := by
  cases h <;> rfl
theorem take_succ_tail (h : Hist w) (k : ℕ) : (h.take (k + 1)).tail = h.tail.take k := by
  cases h <;> simp
theorem qaexec_take : ∀ (p : List (PIns σ w)) (s : σ) (h : Hist w) (k : ℕ) (d : LReq w),
    k < cntQ p → (qaexec p s (h.take k)).2.getD k d = (qaexec p s h).2.getD k d := by
  intro p
  induction p with
  | nil => intro s h k d hk; simp [cntQ] at hk
  | cons ins p ih =>
    intro s h k d hk
    cases ins with
    | up u => exact ih _ h k d (by simpa [cntQ] using hk)
    | acc q u =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [qaexec, List.getD_cons_succ]
        rw [take_succ_headD, take_succ_tail]
        exact ih _ _ k d (by simpa [cntQ] using hk)
theorem idealRun_ievl (A : Adversary w NP) (S : ℕ → Trace) (T : ℕ) :
    ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (h0 : Hist w),
      (∀ k, k < cntQ p → A (h0 ++ (ievl NP hNP p s D S h0.length).2.2.1.take k) =
        toReq NP hNP ((ievl NP hNP p s D S h0.length).2.2.2.getD k (dReq w))) →
      idealRun A S (cntQ p + T) D h0 =
        idealRun A S T (ievl NP hNP p s D S h0.length).2.1 (h0 ++ (ievl NP hNP p s D S h0.length).2.2.1) := by
  intro p
  induction p with
  | nil => intro s D h0 _; simp [cntQ, ievl]
  | cons ins p ih =>
    intro s D h0 hF
    cases ins with
    | up u => exact ih (u s) D h0 hF
    | acc q u =>
      have hq : A h0 = toReq NP hNP (q s) := by
        have := hF 0 (by simp [cntQ]); simpa [ievl] using this
      rw [show cntQ (PIns.acc q u :: p) + T = (cntQ p + T) + 1 by simp [cntQ]; omega]
      simp only [idealRun, hq]
      have e := ih (u s (D (toReq NP hNP (q s)).addr) (S h0.length)) (iD NP (toReq NP hNP (q s)) D)
        (h0 ++ [(D (toReq NP hNP (q s)).addr, S h0.length)])
        (fun k hk => by
          have := hF (k + 1) (by simp [cntQ]; omega)
          simp only [ievl, List.take_succ_cons, List.getD_cons_succ] at this
          simpa [List.length_append] using this)
      simp only [List.length_append, List.length_singleton] at e
      have e2 : (if (toReq NP hNP (q s)).isWrite = true then
          Function.update D (toReq NP hNP (q s)).addr (toReq NP hNP (q s)).data else D) =
          iD NP (toReq NP hNP (q s)) D := rfl
      rw [e2, e]
      simp [ievl]
theorem idealRun_qadv (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) :
    idealRun (qadv NP hNP p s) S (cntQ p) D [] = (ievl NP hNP p s D S 0).2.2.1 := by
  have h := idealRun_ievl NP hNP (qadv NP hNP p s) S 0 p s D [] (fun k hk => by
    simp only [List.nil_append, List.length_nil, qadv]
    rw [List.length_take, Nat.min_eq_left (by rw [ievl_len]; exact hk.le), qaexec_take p s _ k _ hk,
      qaexec_ievl])
  simpa [idealRun] using h
theorem ideal_kernel {β : Type} (Sim : ℕ → PMF (List Trace)) (p : List (PIns σ w)) (s : σ)
    (g : Option (σ × Hist w) → PMF β) :
    (idealExp Sim (qadv NP hNP p s) (cntQ p)).bind (fun oh => g (oh.map fun hs => ((qaexec p s hs).1, hs))) =
      (Sim (cntQ p)).bind fun L =>
        g (some ((ievl NP hNP p s (fun _ => Word.zero w) (fun i => L.getD i []) 0).1,
          (ievl NP hNP p s (fun _ => Word.zero w) (fun i => L.getD i []) 0).2.2.1)) := by
  unfold idealExp
  rw [PMF.bind_map]
  congr 1; funext L
  simp only [Function.comp, Option.map_some, idealRun_qadv, qaexec_ievl]
end ievl
section multi
open Headline.PRun Headline.PForm
variable (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type} (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w))
  {NL : ℕ} (A : Adversary w NL) (S : ℕ → Trace)
theorem kS_eq (x : MS w) (hs : Hist w) : kS (some (x, hs)) = PMF.pure (kO x) := by
  rcases x with ⟨h, _ | _, _⟩ <;> rfl
theorem ctrl_seq (Sim : ℕ → PMF (List Trace)) (T n : ℕ)
    (hn : ∀ v : VT V T 0, cntQ (progM prog A T 0 v) = n) :
    ((muT ν T 0).bind fun v =>
      (idealExp Sim (qadv NP hNP (progM prog A T 0 v) s0) n).bind fun oh =>
        kS (oh.map fun hs => ((qaexec (progM prog A T 0 v) s0 hs).1, hs))) =
      (Sim n).bind fun L => cLaw NP hNP ν prog A (fun i => L.getD i []) T 0 (s0, fun _ => Word.zero w, 0) := by
  have e1 : ∀ v : VT V T 0,
      (idealExp Sim (qadv NP hNP (progM prog A T 0 v) s0) n).bind (fun oh =>
        kS (oh.map fun hs => ((qaexec (progM prog A T 0 v) s0 hs).1, hs))) =
      (Sim n).map fun L => kO (ievl NP hNP (progM prog A T 0 v) s0 (fun _ => Word.zero w)
        (fun i => L.getD i []) 0).1 := by
    intro v
    rw [← hn v, ideal_kernel]
    simp only [kS_eq]
    rfl
  simp_rw [e1]
  unfold cLaw
  simp only [PMF.map]
  rw [PMF.bind_comm]
  rfl
end multi
end Headline.WIdeal
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section lay
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hdisJ : (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ (aJ hX hC h).sbP ∨
    (aJ hX hC h).sbP + 990 ≤ (aJ hX hC h).baseP := (hJ hX hC h).hdis
theorem hlayJ : ∀ j < (aJ hX hC h).L, ∀ x, (((aJ hX hC h).csb j ≤ x ∧ x < (aJ hX hC h).csb j + 990) ∨
    ((aJ hX hC h).cbase j ≤ x ∧ x < (aJ hX hC h).cbase j + (aJ hX hC h).cSp j)) →
    (x < (aJ hX hC h).baseP ∨ (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ x) ∧
      (x < (aJ hX hC h).sbP ∨ (aJ hX hC h).sbP + 960 ≤ x) := (hJ hX hC h).hlay
theorem gates_mkI {I : Inst.IPar w} {nT : ℕ → ℕ} {n2 m₁ m₂ : ℕ} (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ cc ∈ [(mkI I nT n2 m₁ m₂ hC).cA c, (mkI I nT n2 m₁ m₂ hC).cB c, (mkI I nT n2 m₁ m₂ hC).cC c],
      ∀ g ∈ cc, ∀ i, (mkI I nT n2 m₁ m₂ hC).zb ≤ g.addr i := by
  intro cc hcc g hg i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcc
  rcases hcc with rfl | rfl | rfl
  · exact cA_addr hC c g hg i
  · have := cB_addr hC hR c g hg i; unfold aD1 aW1 aD2 at this
    show I.zb ≤ _; omega
  · exact cC_addr hC c g hg i
theorem HLJ : ∀ c, (aJ hX hC h).due c = true → RLay (aJ hX hC h) (pJ hX hC h) c := fun c _ =>
  (hJ hX hC h).rlay c (K_pos h)
    (gates_mkI hC (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) c)
end lay
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.HFinal
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
section gen
variable {α β : Type*}
theorem close_zero_eq (p q : PMF α) (h : Close p q 0) : p = q := by
  ext a
  have h1 := h {a}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h1
  have h2 : |(p a).toReal - (q a).toReal| = 0 := le_antisymm h1 (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at h2
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).1 h2
theorem bind_le_supp {γ : Type*} (μ : PMF α) (f : α → PMF β) (g : α → PMF γ) (y : β) (z : γ)
    (h : ∀ a ∈ μ.support, f a y ≤ g a z) : (μ.bind f) y ≤ (μ.bind g) z := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_right (h a ha) _
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha, zero_mul, zero_mul]
end gen
section oram
open Headline.Access Headline.Rebuild
variable {w : ℕ} (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
attribute [local instance] OptCompactLib.instInhabitedWord in
include hdis hlay HL in
theorem oram_seq0 (hQ : Headline.Restrict.NoQuery a.MP) (hsec : StatSecure a.NP a.MP fP (fun _ => 0))
    (Sim0 : ℕ → PMF (List Trace))
    (hS0 : ∀ (B : Adversary w a.NP) (T : ℕ), Close (realExp a.MP fP B T) (idealExp Sim0 B T) 0)
    {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1) (T : ℕ) :
    ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        mrun (oramM (withR a p)) O (accFam a p O fP fB fE fC) A T 0 (fun _ => Word.zero w)
          (fun _ => Word.zero w) []) =
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        (Sim0 (∑ i ∈ Finset.range T, nR a p i)).bind fun L =>
          cLaw a.NP a.hNP (νAcc a p fP fB fE fC hdis hlay HL O) (progAcc a p fP fB fE fC hdis hlay HL O) A
            (fun i => L.getD i []) T 0 (s0, fun _ => Word.zero w, 0)) := by
  obtain ⟨Sim, h1, h2⟩ := oram_idealE a p fP fB fE fC hdis hlay HL hQ hsec A hNL
  have e : ∀ (B : Adversary w a.NP) (T : ℕ), idealExp Sim B T = idealExp Sim0 B T := fun B T =>
    (close_zero_eq _ _ (h1 B T)).symm.trans (close_zero_eq _ _ (hS0 B T))
  rw [h2 T]
  simp_rw [e]
  congr 1; funext O
  exact ctrl_seq a.NP a.hNP (νAcc a p fP fB fE fC hdis hlay HL O) (progAcc a p fP fB fE fC hdis hlay HL O) A
    Sim0 T _ (fun v => cntQ_progME A (nR a p) (progAcc a p fP fB fE fC hdis hlay HL O)
      (fun c v => (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).spec.1 v) T v)
end oram
end Headline.HFinal
end
section
set_option autoImplicit false
namespace Headline.PData
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg Headline.Rebuild Headline.PProc Headline.PForm Headline.PRun
variable {w : ℕ}
section bridge
variable {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP} {N : Machine w 1021}
  {O : Oracle w}
noncomputable def toDD {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d : PFormD bP SpP sbP MP fP NP hNP S mi mo n) : DD w := ⟨d.V, d.ν, d.prog⟩
theorem toDD_dite {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) :
    toDD (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2) =
      @dite _ c dec (fun h => toDD (d1 h)) (fun h => toDD (d2 h)) := by
  by_cases h : c
  · rw [PFormD.dite_pos _ _ h]; show toDD (d1 h) = _; rw [dif_pos h]
  · rw [PFormD.dite_neg _ _ h]; show toDD (d2 h) = _; rw [dif_neg h]
theorem toDD_chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md 0) :
    ∀ n, toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n) = ddChain (fun j => toDD (h j)) n
  | 0 => rfl
  | n + 1 => by
    show ddComp (toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n)) (toDD (h n)) = _
    rw [toDD_chain I s md hI h n]; rfl
theorem toDD_chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k) = ddChain (fun j => toDD (h j)) k
  | 0 => rfl
  | k + 1 => by
    show ddComp (toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k)) (toDD (h k)) = _
    rw [toDD_chainN I s md hI n h k]; rfl
theorem toDD_chainN' (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j))
    (k : ℕ) : (⟨(PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).V,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).ν,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).prog⟩ : DD w) = ddChain (fun j => toDD (h j)) k :=
  toDD_chainN I s md hI n h k
end bridge
section loopB
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
theorem toDD_loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    toDD (PFormD.loop bP SpP sbP MP fP NP hNP hdis N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI hPhi hG) =
      ddLoop bP SpP C q g n := by
  dsimp only [PFormD.loop, toDD, PFormD.congr, PFormD.cnt_eq]
  rw [toDD_chainN']
  unfold ddLoop
  congr 1; funext j
  refine (toDD_dite _ _).trans ?_
  split_ifs <;> rfl
end loopB
section instA
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLev (j : ℕ) : toDD (pfD_sLev a O hw fP fC hLw hcC c hlay j) = ddLev a O fC c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLev
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hf : a.full c j = true
    · rw [dif_pos hf, if_pos hf]; rfl
    · rw [dif_neg hf, if_neg hf]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sLoop : toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay) = ddLoopL a O fC c := by
  calc toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)
      = ddComp (toDD (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
          (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)) (ddSkip (lvU a)) := rfl
    _ = _ := by
      rw [toDD_chain]
      unfold ddLoopL
      congr 2
      funext j
      exact toDD_sLev a O hw fP fC hLw hcC c hlay j
theorem toDD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII) = ddAccS a O fC c := by
  calc toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
      = ddAccSL a c (toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)) := rfl
    _ = _ := by rw [toDD_sLoop]; rfl
theorem toDD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue) = ddAccF a O fC c := by
  calc toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue)
      = ddComp (toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII))
          (ddComp (ddSkip (dueU a)) (ddSkip ansU)) := rfl
    _ = _ := by rw [toDD_accS]; rfl
end instA
section instR
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLevX (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c j : ℕ) :
    toDD (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j) = ddLevX a p O fE c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLevX
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hx : p.xl c j = true
    · rw [dif_pos hx, if_pos hx]; rfl
    · rw [dif_neg hx, if_neg hx]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    toDD (pfD_sXl a p O hw fP hdis c hnX hCX hxo) = ddLoop a.baseP a.SpP (p.CX c) (qX p.xa0) (gX p.xout) p.nX :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 12 c | exact fun j hj => hxo j hj
theorem toDD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    toDD (pfD_sBl a p O hw fP hdis c hnB hCB hsr) =
      ddLoop a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src) (p.nB c + 1) :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 27 c | exact fun j hj => hsr j hj
end instR
section instW
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL) = ddRb a p O fB fE c := by
  calc toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL)
      = ddRbL a p O fB c (toDD (pfD_sXl a p O H.hw fP hdis c H.hnX H.hCX HL.xo))
          (toDD (PFormD.chain _ _ _ _ _ _ _ (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) .spl
            (fun j => qi_I16 a _ c j) (pfD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c) a.L))
          (toDD (pfD_sBl a p O H.hw fP hdis c H.hnB H.hCB HL.sr)) := rfl
    _ = _ := by
      rw [toDD_sXl, toDD_sBl, toDD_chain]
      unfold ddRb
      congr 2
      funext j
      exact toDD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c j
theorem toDD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL) = ddAccR a p O fB fE fC c := by
  calc toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL)
      = ddComp (toDD (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII))
          (ddComp (ddSkip (dueU (withR a p))) (ddComp (toDD (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL))
            (ddSkip ansU))) := rfl
    _ = _ := congrArg₂ (fun X Y => ddComp X (ddComp (ddSkip (dueU (withR a p))) (ddComp Y (ddSkip ansU))))
        (toDD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
        (toDD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
variable (HL : ∀ c, a.due c = true → RLay a p c)
theorem toDD_accFam (c : ℕ) : toDD (pfD_accFam a p fP fB fE fC hdis hlay HL O c) = ddAcc a p O fB fE fC c := by
  refine (toDD_dite _ _).trans ?_
  unfold ddAcc
  by_cases h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1))
  · rw [dif_pos h, if_pos h]
    refine (toDD_dite _ _).trans ?_
    by_cases hd : a.due (c + 1) = true
    · rw [dif_pos hd, if_pos hd]
      exact toDD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd)
    · rw [dif_neg hd, if_neg hd]
      exact toDD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP h.1.hlL h.1.hlI
        h.1.hIL h.1.hII _
  · rw [dif_neg h, if_neg h]; rfl
theorem accM_eq (c : ℕ) :
    (⟨VAcc a p fP fB fE fC hdis hlay HL O c, νAcc a p fP fB fE fC hdis hlay HL O c,
      progAcc a p fP fB fE fC hdis hlay HL O c⟩ : DD w) = ddAcc a p O fB fE fC c :=
  toDD_accFam a p O fP fB fE fC hdis hlay HL c
theorem accM_transfer
    (Φ : (V : ℕ → Type) → (∀ c, PMF (V c)) → (∀ c, V c → List (PIns (CS w) w)) → Prop)
    (h : Φ (VAcc a p fP fB fE fC hdis hlay HL O) (νAcc a p fP fB fE fC hdis hlay HL O)
      (progAcc a p fP fB fE fC hdis hlay HL O)) :
    Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
  have key : ∀ F : ℕ → DD w, F = ddAcc a p O fB fE fC →
      Φ (fun c => (F c).1) (fun c => (F c).2.1) (fun c => (F c).2.2) →
        Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
    rintro F rfl hF; exact hF
  exact key _ (funext (accM_eq a p O fP fB fE fC hdis hlay HL)) h
end instW
end Headline.PData
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem real_ctrl : ∃ fuel : ℕ, ∀ (Sim0 : ℕ → PMF (List Trace)),
    (∀ (B : Adversary w (NPv N lam)) (T : ℕ), Close (realExp (MPv hC h) (fPv hC h) B T) (idealExp Sim0 B T) 0) →
    ∀ (A : Adversary w N) (T : ℕ) (hh : Hist w),
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => (Sim0 (ipI hX hC h T)).bind fun L =>
          cLawI hX hC h O A L T) (some hh) ≤
        realExp (MI hX hC h) fuel A T (some hh) := by
  obtain ⟨fuel, hfuel⟩ := hard_realRun_ge' hX hC h
  refine ⟨fuel, fun Sim0 hS0 A T hh => ?_⟩
  have hNL : N ≤ 2 ^ w - 1 := by have := h.hNw; have := h.hN; omega
  have hQ : Headline.Restrict.NoQuery (aJ hX hC h).MP :=
    (Classical.choose_spec (Classical.choose_spec (pex (N := N) (lam := lam) hC h))).2.2
  have eM : ∀ (O : Oracle w) (L : List Trace), cLawI hX hC h O A L T =
      cLaw (aJ hX hC h).NP (aJ hX hC h).hNP
        (νAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
          (hlayJ hX hC h) (HLJ hX hC h) O)
        (progAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
          (hlayJ hX hC h) (HLJ hX hC h) O) A
        (fun i => L.getD i []) T 0 (s0, fun _ => Word.zero w, 0) := fun O L =>
    (accM_transfer (aJ hX hC h) (pJ hX hC h) O (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
      (hlayJ hX hC h) (HLJ hX hC h)
      (fun V ν prog => cLaw (V := V) (aJ hX hC h).NP (aJ hX hC h).hNP ν prog A (fun i => L.getD i []) T 0
          (s0, fun _ => Word.zero w, 0) =
        cLaw (aJ hX hC h).NP (aJ hX hC h).hNP
          (νAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
            (hlayJ hX hC h) (HLJ hX hC h) O)
          (progAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
            (hlayJ hX hC h) (HLJ hX hC h) O) A
          (fun i => L.getD i []) T 0 (s0, fun _ => Word.zero w, 0)) rfl)
  simp_rw [eM]
  calc _ = ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            mrun (oramM (withR (aJ hX hC h) (pJ hX hC h))) O
              (accFam (aJ hX hC h) (pJ hX hC h) O (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h)) A T 0
              (fun _ => Word.zero w) (fun _ => Word.zero w) []) (some hh) := by
          rw [HFinal.oram_seq0 (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
            (hlayJ hX hC h) (HLJ hX hC h) hQ (sec hC h) Sim0 hS0 A hNL T]
          rfl
      _ ≤ _ := by
          unfold realExp
          exact HFinal.bind_le_supp _ _ _ _ _ fun O _ => hfuel O A hNL T (fun _ => Word.zero w) hh
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution : ∃ fuel : ℕ, ∀ (Sim0 : ℕ → PMF (List Trace)),
    (∀ (B : Adversary w (NPv N lam)) (T : ℕ), Close (realExp (MPv hC h) (fPv hC h) B T) (idealExp Sim0 B T) 0) →
    ∀ (A : Adversary w N) (T : ℕ) (hh : Hist w),
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => (Sim0 (ipI hX hC h T)).bind fun L =>
          cLawI hX hC h O A L T) (some hh) ≤
        realExp (MI hX hC h) fuel A T (some hh) :=
  @Headline.Pub.real_ctrl w N lam hX hC h
