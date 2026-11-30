-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.stage_primrec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:29.190865+00:00
-- url     : https://prove2.me/submissions/073fd91b-a3c0-436b-838f-9243b872bc0b

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

open EnumeratingComplexity224.Dichotomy

namespace EC224E

/-- canonical sorted list of a list of naturals -/
def canon (L : List ℕ) : List ℕ :=
  (List.range (L.foldr max 0 + 1)).filter (fun a => decide (a ∈ L))

theorem le_foldr_max (L : List ℕ) : ∀ a ∈ L, a ≤ L.foldr max 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    intro a ha
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih a h) (le_max_right _ _)

theorem canon_eq (L : List ℕ) : canon L = L.toFinset.sort (· ≤ ·) := by
  apply List.Subset.antisymm_of_sortedLT
  · intro a ha
    simp only [canon, List.mem_filter, decide_eq_true_eq] at ha
    rw [Finset.mem_sort, List.mem_toFinset]; exact ha.2
  · intro a ha
    rw [Finset.mem_sort, List.mem_toFinset] at ha
    simp only [canon, List.mem_filter, decide_eq_true_eq, List.mem_range]
    exact ⟨Nat.lt_succ_of_le (le_foldr_max L a ha), ha⟩
  · exact (List.pairwise_lt_range.filter _).sortedLT
  · exact Finset.sortedLT_sort _

theorem primrec_canon : Primrec canon := by
  have hmax : Primrec (fun L : List ℕ => L.foldr max 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hmem : PrimrecRel (fun (a : ℕ) (L : List ℕ) => a ∈ L) := by
    have : PrimrecRel (fun (L : List ℕ) (a : ℕ) => ∃ b ∈ L, b = a) :=
      PrimrecRel.exists_mem_list Primrec.eq
    exact (this.swap).of_eq (fun a L => by simp)
  unfold canon
  have := PrimrecRel.listFilter hmem
  exact (this.comp (Primrec.list_range.comp (Primrec.succ.comp hmax)) Primrec.id).of_eq
    (fun L => rfl)

/-- shadow configuration: control, fuel, head, printed list -/
abbrev SConf := ℕ × ℕ × ℕ × List ℕ

def sstep (m : Machine) (p u : Word) (s : SConf) : SConf :=
  match m.evaln (s.2.1 + 1) s.1 with
  | none => (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2)
  | some i =>
    if i.unpair.1 = 0 then (i.unpair.2, 0, s.2.2.1, s.2.2.2)
    else if i.unpair.1 = 1 then
      (i.unpair.2.unpair.2, 0, s.2.2.1, i.unpair.2.unpair.1 :: s.2.2.2)
    else if i.unpair.1 = 2 then
      (Nat.pair i.unpair.2 (if u.getD s.2.2.1 false = true then 1 else 0), 0, s.2.2.1 + 1,
        s.2.2.2)
    else if i.unpair.1 = 3 then
      (Nat.pair i.unpair.2.unpair.2 (paddedRead p i.unpair.2.unpair.1), 0, s.2.2.1, s.2.2.2)
    else if i.unpair.1 = 4 then
      (Nat.pair i.unpair.2.unpair.2 0, 0, s.2.2.1, s.2.2.2)
    else (s.1, 0, s.2.2.1, s.2.2.2)

def srun (m : Machine) (p u : Word) : ℕ → SConf
  | 0 => (0, 0, 0, [])
  | t + 1 => sstep m p u (srun m p u t)

def Rel (c : Configuration) (s : SConf) : Prop :=
  c.control = s.1 ∧ c.fuel = s.2.1 ∧ c.head = s.2.2.1 ∧ c.printed = s.2.2.2.toFinset

theorem extend_eq (u : Word) (i : ℕ) : extend u i = u.getD i false := by
  simp [extend, List.getD_eq_getElem?_getD]

theorem paddedRead_nil (i : ℕ) : paddedRead [] i = 0 := by simp [paddedRead]

theorem rel_step (m : Machine) (p u : Word) (c : Configuration) (s : SConf) (h : Rel c s) :
    Rel (machineStep m p [] (extend u) c) (sstep m p u s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold machineStep sstep
  rw [h1, h2]
  rcases hev : m.evaln (s.2.1 + 1) s.1 with _ | i
  · exact ⟨rfl, rfl, h3, h4⟩
  · simp only
    rcases ht : i.unpair.1 with _ | _ | _ | _ | _ | n
    · exact ⟨rfl, rfl, h3, h4⟩
    · refine ⟨rfl, rfl, h3, ?_⟩
      simp [h4]
    · refine ⟨?_, rfl, ?_, h4⟩
      · simp [extend_eq, h3]
      · simp [h3]
    · exact ⟨rfl, rfl, h3, h4⟩
    · refine ⟨?_, rfl, h3, h4⟩
      simp [paddedRead_nil]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        show n + 1 + 1 + 1 + 1 + 1 ≠ 1 by omega, show n + 1 + 1 + 1 + 1 + 1 ≠ 2 by omega,
        show n + 1 + 1 + 1 + 1 + 1 ≠ 3 by omega, show n + 1 + 1 + 1 + 1 + 1 ≠ 4 by omega]
      exact ⟨rfl, rfl, h3, h4⟩

theorem rel_run (m : Machine) (p u : Word) (t : ℕ) :
    Rel (machineRun m p [] (extend u) t) (srun m p u t) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih => exact rel_step m p u _ _ ih

theorem stage_eq (m : Machine) (p u : Word) (t : ℕ) :
    stageOutput m p [] (extend u) t = (srun m p u t).2.2.2.toFinset :=
  (rel_run m p u t).2.2.2


theorem primrec_paddedRead : Primrec₂ paddedRead := by
  have : Primrec₂ (fun (p : Word) (i : ℕ) =>
      Option.casesOn (p[i]?) 0 (fun b : Bool => if b = true then 2 else 1) : Word → ℕ → ℕ) :=
    Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0)
      ((Primrec.dom_bool (fun b : Bool => if b = true then 2 else 1)).comp Primrec.snd).to₂
  refine this.of_eq (fun p i => ?_)
  unfold paddedRead
  rcases p[i]? with _ | _ | _ <;> rfl

section
variable (m : Machine)

def gsome (a : (Word × Word) × SConf) (i : ℕ) : SConf :=
    if i.unpair.1 = 0 then (i.unpair.2, 0, a.2.2.2.1, a.2.2.2.2)
    else if i.unpair.1 = 1 then
      (i.unpair.2.unpair.2, 0, a.2.2.2.1, i.unpair.2.unpair.1 :: a.2.2.2.2)
    else if i.unpair.1 = 2 then
      (Nat.pair i.unpair.2 (if a.1.2.getD a.2.2.2.1 false = true then 1 else 0), 0,
        a.2.2.2.1 + 1, a.2.2.2.2)
    else if i.unpair.1 = 3 then
      (Nat.pair i.unpair.2.unpair.2 (paddedRead a.1.1 i.unpair.2.unpair.1), 0, a.2.2.2.1,
        a.2.2.2.2)
    else if i.unpair.1 = 4 then
      (Nat.pair i.unpair.2.unpair.2 0, 0, a.2.2.2.1, a.2.2.2.2)
    else (a.2.1, 0, a.2.2.2.1, a.2.2.2.2)

theorem primrec_gsome : Primrec₂ gsome := by
  -- b : ((Word × Word) × SConf) × ℕ
  have hi : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.2) := Primrec.snd
  have ha : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1) := Primrec.fst
  have htag : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hi)
  have hdat : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hi)
  have hd1 : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hdat)
  have hd2 : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hdat)
  have hctl : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp ha)
  have hhead : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha)))
  have hpr : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha)))
  have hp : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp ha)
  have hu : Primrec (fun b : ((Word × Word) × SConf) × ℕ => b.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp ha)
  have heq : ∀ k : ℕ, PrimrecPred (fun b : ((Word × Word) × SConf) × ℕ => b.2.unpair.1 = k) :=
    fun k => Primrec.eq.comp htag (Primrec.const k)
  have z : Primrec (fun _ : ((Word × Word) × SConf) × ℕ => (0 : ℕ)) := Primrec.const 0
  have mk : ∀ {f1 f2 f3 : ((Word × Word) × SConf) × ℕ → ℕ}
      {f4 : ((Word × Word) × SConf) × ℕ → List ℕ},
      Primrec f1 → Primrec f2 → Primrec f3 → Primrec f4 →
      Primrec (fun b => ((f1 b, f2 b, f3 b, f4 b) : SConf)) :=
    fun h1 h2 h3 h4 => h1.pair (h2.pair (h3.pair h4))
  have hbit : Primrec (fun b : ((Word × Word) × SConf) × ℕ =>
      if b.1.1.2.getD b.1.2.2.2.1 false = true then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp ((Primrec.list_getD false).comp hu hhead) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  refine Primrec.ite (heq 0) (mk hdat z hhead hpr) <|
    Primrec.ite (heq 1) (mk hd2 z hhead (Primrec.list_cons.comp hd1 hpr)) <|
    Primrec.ite (heq 2) (mk (Primrec₂.natPair.comp hdat hbit) z (Primrec.succ.comp hhead) hpr) <|
    Primrec.ite (heq 3) (mk (Primrec₂.natPair.comp hd2 (primrec_paddedRead.comp hp hd1)) z hhead hpr) <|
    Primrec.ite (heq 4) (mk (Primrec₂.natPair.comp hd2 z) z hhead hpr) <|
    (mk hctl z hhead hpr)

theorem primrec_sstep : Primrec₂ (fun (x : Word × Word) (s : SConf) => sstep m x.1 x.2 s) := by
  have hev : Primrec (fun a : (Word × Word) × SConf => m.evaln (a.2.2.1 + 1) a.2.1) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.const m)).pair (Primrec.fst.comp Primrec.snd))
  have hnone : Primrec (fun a : (Word × Word) × SConf =>
      ((a.2.1, a.2.2.1 + 1, a.2.2.2.1, a.2.2.2.2) : SConf)) :=
    (Primrec.fst.comp Primrec.snd).pair
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h := Primrec.option_casesOn hev hnone primrec_gsome
  refine (h.of_eq ?_)
  rintro ⟨⟨p, u⟩, s⟩
  simp only [sstep, gsome]
  rcases m.evaln (s.2.1 + 1) s.1 with _ | i <;> rfl

theorem primrec_srun : Primrec (fun x : Word × Word × ℕ => srun m x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : Word × Word × ℕ =>
      (fun s => sstep m x.1 x.2.1 s)^[x.2.2] ((0, 0, 0, []) : SConf)) :=
    Primrec.nat_iterate (Primrec.snd.comp Primrec.snd) (Primrec.const _)
      ((primrec_sstep m).comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)
  refine h.of_eq ?_
  rintro ⟨p, u, t⟩
  simp only
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
end

end EC224E

theorem solution (m : Machine) :
    Primrec (fun x : Word × Word × ℕ =>
      (stageOutput m x.1 [] (extend x.2.1) x.2.2).sort (· ≤ ·)) := by
  have h := EC224E.primrec_canon.comp
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (EC224E.primrec_srun m))
  refine h.of_eq ?_
  rintro ⟨p, u, t⟩
  simp only [EC224E.stage_eq, EC224E.canon_eq]
