-- Prove2me | solution 1 for KleeWalkup67.FiveStep.five_step_incidence_bound
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T11:17:30.331243+00:00
-- url     : https://prove2.me/submissions/2be250ba-f48e-450f-a663-09a2240bbb1f

import Mathlib
import Theorems.hex_94.hex_74.Thm_KleeWalkup67_FiveStep_four_label_exchange
import Theorems.hex_8e.hex_52.Thm_KleeWalkup67_FiveStep_disjoint_label_exchange

/-! The five overlap cases use the checked incidence and reachability clauses below.
   Numerical certificate data are stored as unsigned integers with a table of bit offsets. -/

namespace FiveSAT

/-- Positive and negative literals, represented as two bit sets. -/
abbrev Clause := Nat × Nat
def Holds (v : Nat → Prop) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i) ∨ (c.2.testBit i = true ∧ ¬ v i)

def submask (a b : Nat) : Bool := a &&& b == a

theorem submask_mem {a b i : Nat} (h : submask a b) (hi : a.testBit i) : b.testBit i := by
  have h' : a &&& b = a := beq_iff_eq.mp h
  have := congrArg (fun x : Nat => x.testBit i) h'
  simpa [hi] using this

def Known (v : Nat → Prop) (yes no : Nat) : Prop :=
  (∀ i, yes.testBit i → v i) ∧ (∀ i, no.testBit i → ¬ v i)

theorem initial {v : Nat → Prop} {c : Clause} (h : ¬ Holds v c) : Known v c.2 c.1 := by
  classical
  exact ⟨fun i hi => by by_contra hn; exact h ⟨i,Or.inr ⟨hi,hn⟩⟩,
    fun i hi hv => h ⟨i,Or.inl ⟨hi,hv⟩⟩⟩

theorem must_pos {v : Nat → Prop} {yes no j : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 (no ||| (2^j))) (hn : submask c.2 yes) :
    Known v (yes ||| (2^j)) no := by
  refine ⟨?_,h.2⟩
  intro k hk
  rcases (show yes.testBit k = true ∨ j = k by simpa [Nat.testBit_two_pow] using hk) with hk | rfl
  · exact h.1 _ hk
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · rcases (show no.testBit i = true ∨ j = i by
      simpa [Nat.testBit_two_pow] using submask_mem hp hi) with he | rfl
    · exact (h.2 _ he hv).elim
    · exact hv
  · exact (hv (h.1 _ (submask_mem hn hi))).elim

theorem must_neg {v : Nat → Prop} {yes no j : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 no) (hn : submask c.2 (yes ||| (2^j))) :
    Known v yes (no ||| (2^j)) := by
  refine ⟨h.1,?_⟩
  intro k hk
  rcases (show no.testBit k = true ∨ j = k by simpa [Nat.testBit_two_pow] using hk) with hk | rfl
  · exact h.2 _ hk
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · exact (h.2 _ (submask_mem hp hi) hv).elim
  · rcases (show yes.testBit i = true ∨ j = i by
      simpa [Nat.testBit_two_pow] using submask_mem hn hi) with he | rfl
    · exact (hv (h.1 _ he)).elim
    · exact hv

theorem conflict {v : Nat → Prop} {yes no : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 no) (hn : submask c.2 yes) : False := by
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · exact h.2 _ (submask_mem hp hi) hv
  · exact hv (h.1 _ (submask_mem hn hi))

/-- Each hint gives a previous clause number and a literal forced by that clause.
    Literal zero ends the trace at a conflict. Other literals use an index and a sign. -/
def propagate (db : Nat → Clause) (limit : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (i,lit)::rest, yes, no =>
    if i < limit then
      let c := db i
      if lit = 0 then submask c.1 no && submask c.2 yes
      else
        let j := (lit-1)/2
        let bit := 2^j
        if (lit-1)%2 = 0 then
          submask c.1 (no ||| bit) && submask c.2 yes && propagate db limit rest (yes ||| bit) no
        else submask c.1 no && submask c.2 (yes ||| bit) && propagate db limit rest yes (no ||| bit)
    else false

theorem propagate_sound (db : Nat → Clause) (lim : Nat) (v : Nat → Prop)
    (valid : ∀ i < lim, Holds v (db i)) (steps : List (Nat × Nat)) (yes no : Nat)
    (h : Known v yes no) (check : propagate db lim steps yes no = true) : False := by
  induction steps generalizing yes no with
  | nil => simp [propagate] at check
  | cons pair rest ih =>
    obtain ⟨i,lit⟩ := pair
    simp only [propagate] at check
    by_cases hi : i < lim
    · simp only [if_pos hi] at check
      by_cases hz : lit = 0
      · simp only [if_pos hz,Bool.and_eq_true] at check
        exact conflict (valid i hi) h check.1 check.2
      · simp only [if_neg hz] at check
        split at check
        · simp only [Bool.and_eq_true] at check
          exact ih _ _ (must_pos (valid i hi) h check.1.1 check.1.2) check.2
        · simp only [Bool.and_eq_true] at check
          exact ih _ _ (must_neg (valid i hi) h check.1.1 check.1.2) check.2
    · simp [hi] at check

theorem rup (db : Nat → Clause) (lim : Nat) (v : Nat → Prop)
    (valid : ∀ i < lim, Holds v (db i)) (steps : List (Nat × Nat))
    (check : propagate db lim steps (db lim).2 (db lim).1 = true) : Holds v (db lim) := by
  classical
  by_contra hn
  exact propagate_sound db lim v valid steps _ _ (initial hn) check

theorem empty_clause {v : Nat → Prop} : ¬ Holds v (0,0) := by simp [Holds]

end FiveSAT


namespace FiveAbstract
abbrev Label := Fin 10
abbrev Face := Finset Label
abbrev Family := Finset Face

def Walk (F : Family) (u : Face) (L : Nat) (v : Face) : Prop :=
  ∃ w : Nat → Face, w 0 = u ∧ w L = v ∧ (∀ k ≤ L, w k ∈ F) ∧
    ∀ k < L, (w k \ w (k+1)).card ≤ 1

structure System (F : Family) : Prop where
  card : ∀ s ∈ F, s.card = 5
  partner : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Face, t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t
  links : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : Nat) (w : Nat → Face),
    w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
    ∀ k < L, (w k \ w (k+1)).card ≤ 1

theorem start {F : Family} {s : Face} (hs : s ∈ F) : Walk F s 0 s := by
  exact ⟨fun _ => s,rfl,rfl,fun _ _ => hs,by omega⟩

theorem advance {F : Family} {u s t : Face} {k : Nat} (old : Walk F u k s)
    (ht : t ∈ F) (hstep : (s \ t).card ≤ 1) : Walk F u (k+1) t := by
  obtain ⟨w,h0,hk,hm,hs⟩ := old
  let v := fun i => if i ≤ k then w i else t
  refine ⟨v,by simp [v,h0],by simp [v],?_,?_⟩
  · intro i hi
    by_cases h : i ≤ k <;> simp [v,h,hm,ht]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
    · simpa [v,hil.le,show i+1 ≤ k by omega] using hs i hil
    · simpa [v,hk] using hstep

theorem other_completion {F : Family} (M : System F) {s : Face} (hs : s ∈ F) {i : Label} (hi : i ∈ s) :
    ∃ j : Label, j ∉ s ∧ insert j (s.erase i) ∈ F := by
  obtain ⟨t,⟨ht,hne,sub⟩,-⟩ := M.partner s hs i hi
  have hlt : (s.erase i).card < t.card := by rw [Finset.card_erase_of_mem hi,M.card s hs,M.card t ht]; decide
  obtain ⟨j,hjt,hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have sub' : insert j (s.erase i) ⊆ t := Finset.insert_subset hjt sub
  have eq : insert j (s.erase i) = t := Finset.eq_of_subset_of_card_le sub' (by
    rw [Finset.card_insert_of_notMem hjn,Finset.card_erase_of_mem hi,M.card s hs,M.card t ht])
  refine ⟨j,?_,eq ▸ ht⟩
  intro hj
  have e : j = i := by by_contra h; exact hjn (Finset.mem_erase.mpr ⟨h,hj⟩)
  subst j
  exact hne (eq.symm.trans (Finset.insert_erase hi))

theorem simplex_closed {F : Family} (M : System F) (R T : Face) (hT : T.Nonempty)
    (hdis : Disjoint R T) (hbd : ∀ i ∈ T, R ∪ T.erase i ∈ F) (z : Face) (hz : z ∈ F)
    (hR : R ⊆ z) : ∃ i ∈ T, z = R ∪ T.erase i := by
  obtain ⟨i,hi⟩ := hT
  let B := fun j : Label => R ∪ T.erase j
  obtain ⟨L,w,h0,hL,hm,hs⟩ := M.links (B i) (hbd i hi) z hz
  have stay : ∀ k ≤ L, ∃ j ∈ T, w k = B j := by
    intro k hk
    induction k with
    | zero => exact ⟨i,hi,h0⟩
    | succ k ih =>
      obtain ⟨j,hj,he⟩ := ih (by omega)
      by_cases ee : w (k+1) = B j
      · exact ⟨j,hj,ee⟩
      have hk' : k < L := by omega
      let t := w (k+1)
      have ht : t ∈ F := (hm _ hk).1
      have hle : (B j \ t).card ≤ 1 := he ▸ hs k hk'
      have hn : (B j \ t).Nonempty := by
        by_contra emp
        have sub : B j ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp emp)
        exact ee (Finset.eq_of_subset_of_card_le sub (by rw [M.card _ ht,M.card _ (hbd j hj)])).symm
      have hc : (B j \ t).card = 1 := by have := Finset.card_pos.mpr hn; omega
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
      have hin : p ∈ B j \ t := hp ▸ Finset.mem_singleton_self p
      have hpB := (Finset.mem_sdiff.mp hin).1
      have hpt := (Finset.mem_sdiff.mp hin).2
      have hpR : p ∉ R := by
        intro hpR
        exact hpt ((hm (k+1) hk).2 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hpR,hR hpR⟩))
      have hpT := Finset.mem_erase.mp ((Finset.mem_union.mp hpB).resolve_left hpR)
      have hjR : j ∉ R := fun h => Finset.disjoint_left.mp hdis h hj
      have hjn : j ∉ B j := by simp [B,hjR]
      have hjp : j ∈ B p := Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hpT.1.symm,hj⟩)
      have hpb : B p ≠ B j := fun eq => hjn (eq ▸ hjp)
      have st : (B j).erase p ⊆ t := by
        intro q hq
        by_contra hqn
        have H := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hq).2,hqn⟩
        rw [hp,Finset.mem_singleton] at H
        exact (Finset.mem_erase.mp hq).1 H
      have sb : (B j).erase p ⊆ B p := by
        intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        rcases Finset.mem_union.mp hmem with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,(Finset.mem_erase.mp h).2⟩)
      have uniq := M.partner (B j) (hbd j hj) p hpB
      exact ⟨p,hpT.2,uniq.unique ⟨ht,ee,st⟩ ⟨hbd p hpT.2,hpb,sb⟩⟩
  simpa [hL,B] using stay L le_rfl

def bits : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| bits is

theorem bits_mem (l : List Nat) (i : Nat) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons j l ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def decode (n : Nat) : Face := Finset.univ.filter (fun i => n.testBit i.val)
def encode (s : Face) : Nat := bits (((List.finRange 10).filter fun i => i ∈ s).map Fin.val) % 1024

theorem encode_lt (s : Face) : encode s < 1024 := Nat.mod_lt _ (by decide)
theorem decode_encode (s : Face) : decode (encode s) = s := by
  apply Finset.ext
  intro i
  rw [decode,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,encode]
  change (_ % (2^10)).testBit i.val = true ↔ _
  rw [Nat.testBit_mod_two_pow]
  have hi : i.val < 10 := i.isLt
  simp [hi,bits_mem]
  constructor
  · rintro ⟨a,ha,e⟩; exact Fin.ext e ▸ ha
  · exact fun h => ⟨i,h,rfl⟩

def atom (k : Nat) (s : Face) : Nat := 1024*k + encode s
def valuation (F : Family) (x : Face) (i : Nat) : Prop :=
  if i/1024 = 0 then decode (i%1024) ∈ F else Walk F x (i/1024-1) (decode (i%1024))

theorem value_mem (F : Family) (x s : Face) : valuation F x (atom 0 s) ↔ s ∈ F := by
  simp [valuation,atom,Nat.mod_eq_of_lt (encode_lt s),Nat.div_eq_of_lt (encode_lt s),decode_encode]

theorem value_walk (F : Family) (x s : Face) (k : Nat) :
    valuation F x (atom (k+1) s) ↔ Walk F x k s := by
  have hl := encode_lt s
  have h1 : atom (k+1) s / 1024 = k+1 := by dsimp [atom]; omega
  have h2 : atom (k+1) s % 1024 = encode s := by dsimp [atom]; omega
  simp [valuation,h1,h2,decode_encode]

end FiveAbstract


namespace FiveAbstract
open FiveSAT

abbrev Raw := List Nat × List Nat
def TrueAt (v : Nat → Prop) (c : Raw) : Prop :=
  (∃ i ∈ c.1, v i) ∨ (∃ i ∈ c.2, ¬ v i)

def trivialClause : Raw := ([0],[0])
theorem valid_trivial (v : Nat → Prop) : TrueAt v trivialClause := by
  classical
  by_cases h : v 0 <;> simp [TrueAt, trivialClause,h]

def cX : Face := decode 31
def cY (h : Nat) : Face := decode (31*2^h)
def cP : Face := decode 62
def cQ : Face := decode 930

structure Bad (F : Family) (x y : Face) : Prop where
  system : System F
  left : x ∈ F
  right : y ∈ F
  far : ¬ Walk F x 5 y

inductive Rule where
  | left | right | beginWalk | endWalk | firstShoulder | secondShoulder | fourthShoulder
  | ridge (s i : Nat)
  | three (s t u i : Nat)
  | step (k s t : Nat)
  | boundary (r t z : Nat)

def seed (h : Nat) : Rule → Raw
  | .left => ([atom 0 cX],[])
  | .right => ([atom 0 (cY h)],[])
  | .beginWalk => ([atom 1 cX],[])
  | .endWalk => ([],[atom 6 (cY h)])
  | .firstShoulder => if h=5 then ([atom 0 cP],[]) else trivialClause
  | .secondShoulder => if h=5 then ([atom 0 cQ],[]) else trivialClause
  | .fourthShoulder => if h=4 then ([atom 0 cP],[]) else trivialClause
  | .ridge m a =>
    let s := decode m
    let i : Label := Fin.ofNat 10 a
    if i ∈ s then
      (((List.finRange 10).filter (fun j => j ∉ s)).map (fun j => atom 0 (insert j (s.erase i))),[atom 0 s])
    else trivialClause
  | .three m n l a =>
    let s := decode m
    let t := decode n
    let u := decode l
    let i : Label := Fin.ofNat 10 a
    if i ∈ s ∧ t ≠ s ∧ u ≠ s ∧ t ≠ u ∧ s.erase i ⊆ t ∧ s.erase i ⊆ u then
      ([],[atom 0 s,atom 0 t,atom 0 u])
    else trivialClause
  | .step k m n =>
    let s := decode m
    let t := decode n
    if (s \ t).card ≤ 1 then ([atom (k+2) t],[atom (k+1) s,atom 0 t]) else trivialClause
  | .boundary m n l =>
    let R := decode m
    let T := decode n
    let z := decode l
    if T.Nonempty ∧ Disjoint R T ∧ R ⊆ z ∧ (∀ i ∈ T, z ≠ R ∪ T.erase i) then
      ([],atom 0 z :: (((List.finRange 10).filter (· ∈ T)).map fun i => atom 0 (R ∪ T.erase i)))
    else trivialClause

theorem seed_ok {F : Family} (h : Nat) (B : Bad F cX (cY h))
    (ep4 : h=4 → cP ∈ F) (shoulders : h = 5 → cP ∈ F ∧ cQ ∈ F) (tag : Rule) :
    TrueAt (valuation F cX) (seed h tag) := by
  cases tag with
  | left => exact Or.inl ⟨_,by simp [seed],(value_mem ..).mpr B.left⟩
  | right => exact Or.inl ⟨_,by simp [seed],(value_mem ..).mpr B.right⟩
  | beginWalk => exact Or.inl ⟨_,by simp [seed],(value_walk F cX cX 0).mpr (start B.left)⟩
  | endWalk => exact Or.inr ⟨_,by simp [seed],fun hw => B.far ((value_walk F cX (cY h) 5).mp hw)⟩
  | firstShoulder =>
    by_cases hh : h = 5
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (shoulders hh).1⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | secondShoulder =>
    by_cases hh : h = 5
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (shoulders hh).2⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | fourthShoulder =>
    by_cases hh : h = 4
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (ep4 hh)⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | ridge m a =>
    simp only [seed]
    split
    next hi =>
      by_cases hs : decode m ∈ F
      · obtain ⟨j,hj,hf⟩ := other_completion B.system hs hi
        refine Or.inl ⟨_,List.mem_map.mpr ⟨j,?_,rfl⟩,(value_mem ..).mpr hf⟩
        simp [hj]
      · exact Or.inr ⟨_,by simp,fun e => hs ((value_mem ..).mp e)⟩
    next => exact valid_trivial _
  | three m n l a =>
    simp only [seed]
    split
    next hh =>
      rcases hh with ⟨hi,ht,hu,hne,st,su⟩
      by_contra hn
      have yes : ∀ i ∈ [atom 0 (decode m),atom 0 (decode n),atom 0 (decode l)], valuation F cX i :=
        fun i hi => Classical.byContradiction fun hn' => hn (Or.inr ⟨i,hi,hn'⟩)
      have hm := (value_mem F cX (decode m)).mp (yes _ (by simp))
      have hn' := (value_mem F cX (decode n)).mp (yes _ (by simp))
      have hl := (value_mem F cX (decode l)).mp (yes _ (by simp))
      exact hne ((B.system.partner _ hm _ hi).unique ⟨hn',ht,st⟩ ⟨hl,hu,su⟩)
    next => exact valid_trivial _
  | step k m n =>
    simp only [seed]
    split
    next hh =>
      by_cases hr : Walk F cX k (decode m)
      · by_cases ht : decode n ∈ F
        · exact Or.inl ⟨_,by simp,(value_walk F cX _ (k+1)).mpr (advance hr ht hh)⟩
        · exact Or.inr ⟨_,by simp,fun e => ht ((value_mem ..).mp e)⟩
      · exact Or.inr ⟨_,by simp,fun e => hr ((value_walk ..).mp e)⟩
    next => exact valid_trivial _
  | boundary m n l =>
    simp only [seed]
    split
    next hh =>
      rcases hh with ⟨hn,hd,hs,hout⟩
      by_contra hbad
      have hz : decode l ∈ F := by
        by_contra h
        exact hbad (Or.inr ⟨_,List.mem_cons_self,fun e => h ((value_mem ..).mp e)⟩)
      have hbd : ∀ i ∈ decode n, decode m ∪ (decode n).erase i ∈ F := by
        intro i hi
        by_contra he
        apply hbad
        refine Or.inr ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,?_,rfl⟩),?_⟩
        · simp [hi]
        · exact fun e => he ((value_mem ..).mp e)
      obtain ⟨i,hi,he⟩ := simplex_closed B.system _ _ hn hd hbd _ hz hs
      exact hout i hi he
    next => exact valid_trivial _

end FiveAbstract


namespace FiveAbstract
open FiveSAT

/- A literal in a geometric rule must occur in the corresponding SAT clause with its sign. -/
def covers (fromVar toVar : Nat → Nat) (c : Clause) (r : Raw) : Bool :=
  r.1.all (fun i => fromVar (toVar i) == i && c.1.testBit (toVar i)) &&
  r.2.all (fun i => fromVar (toVar i) == i && c.2.testBit (toVar i))

theorem covers_sound {fromVar toVar : Nat → Nat} {c : Clause} {r : Raw}
    {v : Nat → Prop} (hc : covers fromVar toVar c r) (hr : TrueAt v r) :
    Holds (v ∘ fromVar) c := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hc
  obtain ⟨i,hi,hv⟩|⟨i,hi,hv⟩ := hr
  · obtain ⟨eq,hm⟩ := hc.1 i hi
    exact ⟨toVar i,Or.inl ⟨hm,by simpa [Function.comp_def,eq] using hv⟩⟩
  · obtain ⟨eq,hm⟩ := hc.2 i hi
    exact ⟨toVar i,Or.inr ⟨hm,by simpa [Function.comp_def,eq] using hv⟩⟩

def unpack (refs lits : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n+1, x, y => (x % refs,y % lits) :: unpack refs lits n (x / refs) (y / lits)

structure Certificate where
  nroot : Nat
  bank : Nat → Clause
  fromVar : Nat → Nat
  toVar : Nat → Nat
  rule : Nat → Rule
  hints : Nat → List (Nat × Nat)

def Certificate.check (C : Certificate) (h i : Nat) : Bool :=
  if i < C.nroot then covers C.fromVar C.toVar (C.bank i) (seed h (C.rule i))
  else propagate C.bank i (C.hints (i-C.nroot)) (C.bank i).2 (C.bank i).1

def Checked (f : Nat → Bool) (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → f i = true

theorem by_table (f : Nat → Bool) (lo hi : Nat)
    (ok : ((List.range' lo (hi-lo)).all f) = true) : Checked f lo hi := by
  intro i hl hh
  apply List.all_eq_true.mp ok i
  rw [List.mem_range'_1]
  omega

theorem by_halves {f : Nat → Bool} {lo mid hi : Nat}
    (a : Checked f lo mid) (b : Checked f mid hi) : Checked f lo hi := by
  intro i hl hh
  by_cases h : i < mid
  · exact a i hl h
  · exact b i (by omega) hh

theorem rule_out (h : Nat) (C : Certificate) (last : Nat)
    (checked : Checked (C.check h) 0 (last+1)) (ends : C.bank last = (0,0))
    {F : Family} (B : Bad F cX (cY h)) (ep4 : h=4 → cP ∈ F) (ep : h=5 → cP ∈ F ∧ cQ ∈ F) : False := by
  let v := valuation F cX ∘ C.fromVar
  have good : ∀ i, i ≤ last → Holds v (C.bank i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hl
      have ok := checked i (Nat.zero_le _) (by omega)
      by_cases hir : i < C.nroot
      · exact covers_sound (by simpa [Certificate.check,hir] using ok) (seed_ok h B ep4 ep (C.rule i))
      · apply rup C.bank i v (fun j hj => ih j hj (by omega)) (C.hints (i-C.nroot))
        simpa [Certificate.check,hir] using ok
  exact empty_clause (ends ▸ good last le_rfl)

end FiveAbstract


namespace FiveAbstract
abbrev Perm := Equiv.Perm Label
def rename (e : Perm) (s : Face) : Face := s.map e.toEmbedding
def relabel (e : Perm) (F : Family) : Family := F.image (rename e)

@[simp] theorem undo (e : Perm) (s : Face) : rename e.symm (rename e s) = s := by
  ext j; simp [rename,Finset.mem_map_equiv]

theorem rename_inj (e : Perm) : Function.Injective (rename e) := Finset.map_injective _

@[simp] theorem relabel_mem (e : Perm) (F : Family) (s : Face) : rename e s ∈ relabel e F ↔ s ∈ F := by
  simp [relabel,Finset.mem_image,(rename_inj e).eq_iff]

theorem map_member (e : Perm) {F : Family} {s : Face} (h : s ∈ relabel e F) :
    ∃ t ∈ F, rename e t = s := Finset.mem_image.mp h

theorem rename_sub (e : Perm) (s t : Face) : rename e s ⊆ rename e t ↔ s ⊆ t := Finset.map_subset_map
theorem rename_diff (e : Perm) (s t : Face) : (rename e s \ rename e t).card = (s \ t).card := by
  simp only [rename,← Finset.map_sdiff,Finset.card_map]

theorem walk_map (e : Perm) {F : Family} {s t : Face} {n : Nat} (h : Walk F s n t) :
    Walk (relabel e F) (rename e s) n (rename e t) := by
  obtain ⟨w,h0,hL,hm,hs⟩ := h
  exact ⟨rename e ∘ w,congrArg _ h0,congrArg _ hL,fun k hk => (relabel_mem ..).mpr (hm k hk),
    fun k hk => by simpa only [Function.comp_apply,rename_diff] using hs k hk⟩

theorem sys_map (e : Perm) {F : Family} (M : System F) : System (relabel e F) := by
  constructor
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := map_member e hs
    simpa [rename] using M.card z hz
  · intro s hs i hi
    obtain ⟨z,hz,rfl⟩ := map_member e hs
    have hi' := Finset.mem_map_equiv.mp hi
    obtain ⟨t,⟨ht,htz,hsub⟩,uniq⟩ := M.partner z hz (e.symm i) hi'
    have erase_eq : (rename e z).erase i = rename e (z.erase (e.symm i)) := by
      simp [rename,Finset.map_erase]
    refine ⟨rename e t,⟨(relabel_mem ..).mpr ht, fun h => htz (rename_inj e h),?_⟩,?_⟩
    · rw [erase_eq,rename_sub]; exact hsub
    · rintro u ⟨hu,hne,hsu⟩
      obtain ⟨v,hv,rfl⟩ := map_member e hu
      rw [erase_eq,rename_sub] at hsu
      exact congrArg (rename e) (uniq v ⟨hv,fun h => hne (congrArg _ h),hsu⟩)
  · intro s hs t ht
    obtain ⟨u,hu,rfl⟩ := map_member e hs
    obtain ⟨v,hv,rfl⟩ := map_member e ht
    obtain ⟨L,w,h0,hL,hm,hw⟩ := M.links u hu v hv
    refine ⟨L,rename e ∘ w,congrArg _ h0,congrArg _ hL,?_,fun k hk => by simpa only [Function.comp_apply,rename_diff] using hw k hk⟩
    intro k hk
    refine ⟨(relabel_mem ..).mpr (hm k hk).1,?_⟩
    change u.map e.toEmbedding ∩ v.map e.toEmbedding ⊆ (w k).map e.toEmbedding
    rw [← Finset.map_inter,Finset.map_subset_map]
    exact (hm k hk).2

theorem Bad.map {F : Family} {s t : Face} (B : Bad F s t) (e : Perm) :
    Bad (relabel e F) (rename e s) (rename e t) := by
  refine ⟨sys_map e B.system,(relabel_mem ..).mpr B.left,(relabel_mem ..).mpr B.right,?_⟩
  intro hw
  have hu : relabel e.symm (relabel e F) = F := by
    ext u
    simp [relabel,Finset.mem_image,Function.comp_def,undo]
  exact B.far (by simpa [hu] using walk_map e.symm hw)

def colour (s t : Face) (i : Label) : Bool × Bool := (decide (i∈s),decide (i∈t))
def cell (s t : Face) : Bool × Bool → Face
  | (true,true) => s ∩ t
  | (true,false) => s \ t
  | (false,true) => t \ s
  | (false,false) => (s ∪ t)ᶜ

theorem fibre (s t : Face) (p : Bool × Bool) :
    Fintype.card {i : Label // colour s t i = p} = (cell s t p).card := by
  rw [Fintype.card_subtype]
  congr 1
  apply Finset.ext
  intro i
  cases p with
  | mk x y => cases x <;> cases y <;> simp [cell,colour,and_comm]

theorem match_pair (s t x y : Face) (h1 : s.card=x.card) (h2 : t.card=y.card)
    (h3 : (s∩t).card=(x∩y).card) :
    ∃ e : Perm, rename e s=x ∧ rename e t=y := by
  classical
  have hcard : ∀ p, (cell s t p).card = (cell x y p).card := by
    rintro ⟨a,b⟩
    have st := Finset.card_sdiff_add_card_inter s t
    have ts := Finset.card_sdiff_add_card_inter t s
    have xy := Finset.card_sdiff_add_card_inter x y
    have yx := Finset.card_sdiff_add_card_inter y x
    have c1 := Finset.card_union_add_card_inter s t
    have c2 := Finset.card_union_add_card_inter x y
    rw [Finset.inter_comm t s] at ts
    rw [Finset.inter_comm y x] at yx
    cases a <;> cases b <;> simp only [cell,Finset.card_compl] <;> omega
  let g := fun p => Fintype.equivOfCardEq (((fibre s t p).trans (hcard p)).trans (fibre x y p).symm)
  let e := Equiv.ofFiberEquiv g
  have he (i : Label) : colour x y (e i) = colour s t i := Equiv.ofFiberEquiv_map g i
  refine ⟨e,?_,?_⟩
  · apply Finset.ext
    intro i
    rw [rename,Finset.mem_map_equiv]
    have H := congrArg Prod.fst (he (e.symm i))
    simpa [colour,iff_comm] using H
  · apply Finset.ext
    intro i
    rw [rename,Finset.mem_map_equiv]
    have H := congrArg Prod.snd (he (e.symm i))
    simpa [colour,iff_comm] using H

theorem canonical {F : Family} {s t : Face} (B : Bad F s t) :
    ∃ h : Fin 6, ∃ G : Family, Bad G cX (cY h.val) := by
  have hu := B.system.card _ B.left
  have hv := B.system.card _ B.right
  have hi := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  let h : Fin 6 := ⟨5-(s∩t).card,by omega⟩
  have hc : cX.card = 5 := by decide
  have refs : ∀ j : Fin 6, (cY j.val).card=5 ∧ (cX∩cY j.val).card=5-j.val := by decide
  have hx : (s∩t).card = (cX∩cY h.val).card := by rw [(refs h).2]; dsimp [h]; omega
  obtain ⟨e,he1,he2⟩ := match_pair s t cX (cY h.val) (hu.trans hc.symm) (hv.trans (refs h).1.symm) hx
  exact ⟨h,relabel e F,he1 ▸ he2 ▸ B.map e⟩

def moveTwo (a b i j : Label) : Perm :=
  let e := Equiv.swap a i
  e.trans (Equiv.swap (e b) j)

def normalizeShoulders (i k b j : Label) : Perm :=
  (moveTwo i k 0 1).trans (moveTwo b j 5 6)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalized_labels : ∀ i k b j : Label,
    i ∈ cX → k ∈ cX → b ∈ cY 5 → j ∈ cY 5 → i ≠ k → b ≠ j →
      let e := normalizeShoulders i k b j
      rename e cX = cX ∧ rename e (cY 5) = cY 5 ∧
      rename e (insert b (cX.erase i)) = cP ∧ rename e (insert k ((cY 5).erase j)) = cQ := by
  decide +kernel

theorem shoulders {F : Family} (B : Bad F cX (cY 5)) :
    ∃ G : Family, Bad G cX (cY 5) ∧ cP ∈ G ∧ cQ ∈ G := by
  have colourX : ∀ p : Label, p ∉ cX → p ∈ cY 5 := by decide
  have colourY : ∀ p : Label, p ∉ cY 5 → p ∈ cX := by decide
  have spare : ∀ b c : Label, ∃ j ∈ cY 5, j ≠ b ∧ j ≠ c := by decide
  obtain ⟨b0,hb0,hw0⟩ := other_completion B.system B.left (i:=0) (by decide)
  obtain ⟨b1,hb1,hw1⟩ := other_completion B.system B.left (i:=1) (by decide)
  obtain ⟨j,hj,hj0,hj1⟩ := spare b0 b1
  obtain ⟨k,hk,hq⟩ := other_completion B.system B.right hj
  have choosePair : ∃ i ∈ cX, ∃ b ∈ cY 5, i ≠ k ∧ b ≠ j ∧ insert b (cX.erase i) ∈ F := by
    by_cases he : k = 0
    · exact ⟨1,by decide,b1,colourX _ hb1,by rw [he]; decide,hj1.symm,hw1⟩
    · exact ⟨0,by decide,b0,colourX _ hb0,Ne.symm he,hj0.symm,hw0⟩
  obtain ⟨i,hi,b,hb,hik,hbj,hp⟩ := choosePair
  let e := normalizeShoulders i k b j
  obtain ⟨hx,hy,hp',hq'⟩ := normalized_labels i k b j hi (colourY _ hk) hb hj hik hbj
  exact ⟨relabel e F,hx ▸ hy ▸ B.map e,hp' ▸ (relabel_mem e F _).mpr hp,
    hq' ▸ (relabel_mem e F _).mpr hq⟩

theorem fourth_shoulder {F : Family} (B : Bad F cX (cY 4)) :
    ∃ G : Family, Bad G cX (cY 4) ∧ cP ∈ G := by
  let R : Face := {4}
  let T : Face := {0,1,2,3,9}
  have hR : R ⊆ cY 4 := by decide
  have hT : T.Nonempty := by decide
  have hd : Disjoint R T := by decide
  have hz : ∀ i ∈ T, cY 4 ≠ R ∪ T.erase i := by decide
  have part : ∀ i : Label, i ∈ T → i ≠ 9 → i ∈ cX ∧ i ≠ 4 := by decide
  have equivFace : ∀ i : Label, i ∈ T → i ≠ 9 →
      R ∪ T.erase i = insert 9 (cX.erase i) := by decide
  have outside : ∀ b : Label, b ∉ cX → b ≠ 9 → b ∈ cY 4 := by decide
  have hx9 : R ∪ T.erase 9 = cX := by decide
  have ex : ∃ i ∈ cX, i ≠ 4 ∧ ∃ b ∈ cY 4, b ∉ cX ∧ insert b (cX.erase i) ∈ F := by
    by_contra hn
    have boundary : ∀ i ∈ T, R ∪ T.erase i ∈ F := by
      intro i hi
      by_cases e : i=9
      · simpa [e,hx9] using B.left
      · obtain ⟨hw,hn4⟩ := part i hi e
        obtain ⟨b,hb,hs⟩ := other_completion B.system B.left hw
        have h9 : b = 9 := Classical.byContradiction fun h => hn ⟨i,hw,hn4,b,outside b hb h,hb,hs⟩
        rwa [equivFace i hi e,← h9]
    obtain ⟨i,hi,h⟩ := simplex_closed B.system R T hT hd boundary _ B.right hR
    exact hz i hi h
  obtain ⟨i,hi,hi4,b,hb,hbx,hp⟩ := ex
  let E := fun i b : Label => (Equiv.swap i 0).trans (Equiv.swap b 5)
  have known : ∀ i b : Label, i∈cX → i≠4 → b∈cY 4 → b∉cX →
      rename (E i b) cX = cX ∧ rename (E i b) (cY 4) = cY 4 ∧
      rename (E i b) (insert b (cX.erase i)) = cP := by decide +kernel
  obtain ⟨hx,hy,hm⟩ := known i b hi hi4 hb hbx
  exact ⟨relabel (E i b) F,hx ▸ hy ▸ B.map (E i b),hm ▸ (relabel_mem (E i b) F _).mpr hp⟩

end FiveAbstract

open FiveSAT FiveAbstract
namespace KWCase1
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 65536


/-- Consecutive 16-bit offsets locate each unsigned integer in a block. -/
private def field (offsets data j : Nat) : Nat :=
  let l := (offsets >>> (16*j)) % 65536
  let u := (offsets >>> (16*(j+1))) % 65536
  (data >>> l) % (1 <<< (u-l))

private def clauseFrom (width : Nat) : Nat → Nat → Clause
  | 0,_ => (0,0)
  | k+1,n =>
    let pair := clauseFrom width k (n >>> width)
    let lit := n % (1 <<< width)
    let bit := 1 <<< (lit/2)
    if lit%2 = 0 then (pair.1 ||| bit,pair.2) else (pair.1,pair.2 ||| bit)

private def hintFrom (r l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | k+1,n => ((n % (1 <<< r)),(n >>> r) % (1 <<< l)) :: hintFrom r l k (n >>> (r+l))

private def unpackRule (n : Nat) : Rule :=
  let a := (n >>> 4) % 1024
  let b := (n >>> 14) % 1024
  let c := (n >>> 24) % 1024
  let d := (n >>> 34) % 1024
  match n % 16 with
  | 0 => .left
  | 1 => .right
  | 2 => .beginWalk
  | 3 => .endWalk
  | 4 => .firstShoulder
  | 5 => .secondShoulder
  | 6 => .fourthShoulder
  | 7 => .ridge a b
  | 8 => .three a b c d
  | 9 => .step a b c
  | _ => .boundary a b c

private def packedClauses (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (field 0xdc00dc00cf00c200b500a9008e00730058003e00240017000b00010000 0xa00c806003c03506780e604a01c409203f02400f408e03f80e00c03 j)

private def fromVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (Nat.shiftRight 0xb0f4879c3ca1ea8f4479a3c91ea4f427993c89ea2f41798bc85ec1f50fa07cc3e41f507e03ec1f40f907c43c11e04f017807c01f (j*13) % 8192)

private def toVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 97 then (if g < 48 then (if g < 24 then (if g < 12 then (if g < 6 then (if g < 3 then (if g < 1 then 0 else (if g < 2 then (Nat.shiftRight 0x40000000000000000000000000000000000000 (j*5) % 32) else (Nat.shiftRight 0x80000000000000000000000000000000000000 (j*5) % 32))) else (if g < 4 then 0 else (if g < 5 then (Nat.shiftRight 0xc0000000000000000000000000000000000000 (j*5) % 32) else 0))) else (if g < 9 then (if g < 7 then 0 else (if g < 8 then 0 else (Nat.shiftRight 0x100000000000000000000000000000000000000 (j*5) % 32))) else 0)) else (if g < 18 then (if g < 15 then 0 else (if g < 16 then 0 else (if g < 17 then (Nat.shiftRight 0x140000000000000000000000000000000000000 (j*5) % 32) else 0))) else 0)) else (if g < 36 then (if g < 30 then 0 else (if g < 33 then (if g < 31 then 0 else (if g < 32 then 0 else (Nat.shiftRight 0x3000000000000000000000000000000000000000 (j*5) % 32))) else 0)) else 0)) else (if g < 72 then (if g < 60 then 0 else (if g < 66 then (if g < 63 then 0 else (if g < 64 then 0 else (if g < 65 then (Nat.shiftRight 0x3800000000000000000000000000000000000000 (j*5) % 32) else (Nat.shiftRight 0x2c0000000000000000000000000000000000000 (j*5) % 32)))) else (if g < 69 then (if g < 67 then (Nat.shiftRight 0x400000000000000000000000000000000000000 (j*5) % 32) else (if g < 68 then 0 else (Nat.shiftRight 0x500000000000000000000000000000000000000 (j*5) % 32))) else 0))) else (if g < 84 then (if g < 78 then (if g < 75 then (if g < 73 then (Nat.shiftRight 0x600000000000000000000000000000000000000 (j*5) % 32) else 0) else 0) else (if g < 81 then (if g < 79 then 0 else (if g < 80 then 0 else (Nat.shiftRight 0x700000000000000000000000000000000000000 (j*5) % 32))) else 0)) else (if g < 90 then 0 else (if g < 93 then 0 else (if g < 95 then 0 else (if g < 96 then 0 else (Nat.shiftRight 0x4000000000000000000000000000000000000000 (j*5) % 32)))))))) else (if g < 145 then (if g < 121 then (if g < 109 then (if g < 103 then (if g < 100 then (if g < 98 then (Nat.shiftRight 0x300000000000000000000000000000000000000 (j*5) % 32) else (if g < 99 then (Nat.shiftRight 0x440000000000000000000000000000000000000 (j*5) % 32) else 0)) else (if g < 101 then (Nat.shiftRight 0x540000000000000000000000000000000000000 (j*5) % 32) else 0)) else (if g < 106 then (if g < 104 then 0 else (if g < 105 then (Nat.shiftRight 0x640000000000000000000000000000000000000 (j*5) % 32) else 0)) else 0)) else (if g < 115 then (if g < 112 then 0 else (if g < 113 then (Nat.shiftRight 0x740000000000000000000000000000000000000 (j*5) % 32) else 0)) else 0)) else (if g < 133 then (if g < 127 then 0 else (if g < 130 then (if g < 128 then 0 else (if g < 129 then (Nat.shiftRight 0x4800000000000000000000000000000000000000 (j*5) % 32) else (Nat.shiftRight 0x340000000000000000000000000000000000000 (j*5) % 32))) else (if g < 131 then (Nat.shiftRight 0x480000000000000000000000000000000000000 (j*5) % 32) else (if g < 132 then 0 else (Nat.shiftRight 0x580000000000000000000000000000000000000 (j*5) % 32))))) else (if g < 139 then (if g < 136 then 0 else (if g < 137 then (Nat.shiftRight 0x680000000000000000000000000000000000000 (j*5) % 32) else 0)) else (if g < 142 then 0 else (if g < 143 then 0 else (if g < 144 then 0 else (Nat.shiftRight 0x780000000000000000000000000000000000000 (j*5) % 32))))))) else (if g < 169 then (if g < 157 then 0 else (if g < 163 then (if g < 160 then 0 else (if g < 161 then (Nat.shiftRight 0x5000000000000000000000000000000000000000 (j*5) % 32) else (if g < 162 then (Nat.shiftRight 0x380000000000000000000000000000000000000 (j*5) % 32) else (Nat.shiftRight 0x4c0000000000000000000000000000000000000 (j*5) % 32)))) else (if g < 166 then (if g < 164 then 0 else (if g < 165 then (Nat.shiftRight 0x5c0000000000000000000000000000000000000 (j*5) % 32) else 0)) else (if g < 167 then 0 else (if g < 168 then 0 else (Nat.shiftRight 0x6c0000000000000000000000000000000000000 (j*5) % 32)))))) else (if g < 181 then (if g < 175 then 0 else (if g < 178 then (if g < 176 then 0 else (if g < 177 then (Nat.shiftRight 0x7c0000000000000000000000000000000000000 (j*5) % 32) else 0)) else 0)) else (if g < 187 then 0 else (if g < 190 then 0 else (if g < 192 then 0 else (if g < 193 then 0 else (Nat.shiftRight 0x3c0000000000000000000000000000000000000 (j*5) % 32)))))))))

private def rules (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (field 0x970079005c003f002200050003000100000000 0x7c0f8093f07c039f83e014fc1f0067e0f8013d j)

private def steps (i : Nat) : Nat :=
  let g := i / 16
  let j := i % 16
  (field 0xa6007c005d003e001f0000 0x22030c55c04e08276078104680e8207c81c040d203 j)

private def C : Certificate where
  nroot := 9
  bank i := let d := packedClauses i; clauseFrom 7 (d%256) (d >>> 8)
  fromVar := fromVar
  toVar := toVar
  rule i := unpackRule (rules i)
  hints i := let d := steps i; hintFrom 4 6 (d%256) (d >>> 8)

private theorem check0 : Checked (C.check 1) 0 14 := by_table _ _ _ (by rfl)

theorem impossible {F : Family} (B : Bad F cX (cY 1)) (ep4 : 1=4 → cP ∈ F) (ep : 1=5 → cP ∈ F ∧ cQ ∈ F) : False :=
  rule_out 1 C 13 check0 (by rfl) B ep4 ep

end KWCase1

open FiveSAT FiveAbstract
namespace KWCase2
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 65536


/-- Consecutive 16-bit offsets locate each unsigned integer in a block. -/
private def field (offsets data j : Nat) : Nat :=
  let l := (offsets >>> (16*j)) % 65536
  let u := (offsets >>> (16*(j+1))) % 65536
  (data >>> l) % (1 <<< (u-l))

private def clauseFrom (width : Nat) : Nat → Nat → Clause
  | 0,_ => (0,0)
  | k+1,n =>
    let pair := clauseFrom width k (n >>> width)
    let lit := n % (1 <<< width)
    let bit := 1 <<< (lit/2)
    if lit%2 = 0 then (pair.1 ||| bit,pair.2) else (pair.1,pair.2 ||| bit)

private def hintFrom (r l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | k+1,n => ((n % (1 <<< r)),(n >>> r) % (1 <<< l)) :: hintFrom r l k (n >>> (r+l))

private def unpackRule (n : Nat) : Rule :=
  let a := (n >>> 4) % 1024
  let b := (n >>> 14) % 1024
  let c := (n >>> 24) % 1024
  let d := (n >>> 34) % 1024
  match n % 16 with
  | 0 => .left
  | 1 => .right
  | 2 => .beginWalk
  | 3 => .endWalk
  | 4 => .firstShoulder
  | 5 => .secondShoulder
  | 6 => .fourthShoulder
  | 7 => .ridge a b
  | 8 => .three a b c d
  | 9 => .step a b c
  | _ => .boundary a b c

private def packedClauses (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 3 then (if g < 1 then (field 0x40203e303c403a50386036703480329030a02eb02cd02af0291027302550237021901fb01dd01bf01a10183016501560148013b013a010500d0009b006600310000 0x3590cb01eb1b8403ca4f4c079496880f28fc801e5197e03c62ef8076c5df00e08bbe01f22ef807887b101e21ab407882a001e206700778aba01de26dc077809801da2ae4076809701d626d407588b201d6025807f406a01b00ea504c4438140d32824201a0806893120f0c03035c88807838101ae38343018040d1412100e0c06 j) else (if g < 2 then (field 0x3f503d503b50395037503550335031502f502d502b50295027502550235021501f501d501b50195017501550136011700f800d900ba009b007c005d003e001f0000 0x14e3b18074e33000746433007463f240746370c0746330007422ef8073e2ef407362ef807322ef4072e2ef0072a2ef807262ef407222ef0071e2ef8071a2ef407122ef8070e2ef4070a2ef007062ef807022ef407fc5de00fd8bbe01f9177a03ea474007d476380f994d601f327a803de433407bc6e200f594d501eb25a203 j) else (field 0x380036c035803450333031e030902fb02e602d802c302ae02a0027a0254022f020a01e501c001a00180016001400120010000e000c000a000800060004000200000 0xf6202d5a02a80059c0155d00a6dc05800d5c80ae019b50145900ac018c745c041211b170104f8c8b80825c542c0412e26120209711070104ad23a003ad219a03ad1d8e03ad1b8803ab239e03ab219803ab1d8c03ab1b8603a923a003a91f9403a91d8e03a9198203a7239e03a71f9203 j))) else (if g < 4 then (field 0x21401fc01e401cc01b4019c018c017c016c015c014c013c012c011c010c00fc00ec00dc00cc00bc00ac009d008e007f0068005c004d0041003200270018000e0000 0xa71902a32102a31f02a31b02a31902a1019f019b01990197019501930191018f018d0189018701850183018101fe03e407d80f97a02f01c603a036c0680c101c07901 j) else (if g < 5 then (field 0x2f502e502d502c502a502900273024c021f020801f801e801d201bc01a70192017d0168015001380120010800f000d800c000a80090007800600048003000180000 0x150034e034603514d44073a2028d35101f573a8a204a9413110e02f56f02ab01ad018c740a11b02f8c81542c0a6120510702ad2302ad2102ad1d02ad1b02ab2302ab2102ab1d02ab1b02a92302a91f02a91d02a91902a72302a71f02a71d02 j) else (field 0x500050004200350027001a000d0000 0x8007403180fc07a03901 j))))

private def fromVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 1 then (Nat.shiftRight 0x82eb1750bb43d81eb0f507b01f60fa07c83e31c14e06704b815c06e08f02780bc03e087823c09e02f00f843a11d04e817407a01f (j*13) % 8192) else (if g < 2 then (Nat.shiftRight 0x65e61f28f907c63e4879c3ca1e88f347923d09e64f227a8bd05e62f217a87d03e61f20fa43ae1d50ec475a3a91d84eb27513b45d (j*13) % 8192) else (Nat.shiftRight 0x4c71e3929c74e4671b3965c92e3972ab915c6ae53721b8cdcb1e48f1c7953c89e34f29790bc (j*13) % 8192)))

private def toVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 98 then (if g < 49 then (if g < 24 then (if g < 12 then (if g < 6 then (if g < 3 then (if g < 1 then 0 else (if g < 2 then (Nat.shiftRight 0x180800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0x1c1000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 4 then (Nat.shiftRight 0xb0000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 5 then (Nat.shiftRight 0x201800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xc0000000000000000000000000000000000000000000000000 (j*7) % 128)))) else (if g < 9 then (if g < 7 then (Nat.shiftRight 0xf0000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 8 then 0 else (Nat.shiftRight 0x242000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 10 then (Nat.shiftRight 0xd0000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 11 then (Nat.shiftRight 0x100000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)))) else (if g < 18 then (if g < 15 then (if g < 13 then (Nat.shiftRight 0x120000000000000000000000000000000000000000000000000 (j*7) % 128) else 0) else (if g < 16 then 0 else (if g < 17 then (Nat.shiftRight 0x282800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xe0000000000000000000000000000000000000000000000000 (j*7) % 128)))) else (if g < 21 then (if g < 19 then (Nat.shiftRight 0x110000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 20 then 0 else (Nat.shiftRight 0x130000000000000000000000000000000000000000000000000 (j*7) % 128))) else 0))) else (if g < 36 then (if g < 30 then (if g < 27 then (if g < 25 then (Nat.shiftRight 0x140000000000000000000000000000000000000000000000000 (j*7) % 128) else 0) else 0) else (if g < 33 then (if g < 31 then 0 else (if g < 32 then 0 else (Nat.shiftRight 0x2a000000000000000000000000000000000000000000000000000000 (j*7) % 128))) else 0)) else 0)) else (if g < 73 then (if g < 61 then 0 else (if g < 67 then (if g < 64 then 0 else (if g < 65 then (Nat.shiftRight 0x2c000000000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 66 then (Nat.shiftRight 0xa8c800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xb8e800000000000000000000000000000000000000000000000000 (j*7) % 128)))) else (if g < 70 then (if g < 68 then 0 else (if g < 69 then (Nat.shiftRight 0xc90800000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)) else (if g < 71 then 0 else (if g < 72 then 0 else (Nat.shiftRight 0xd52000000000000000000000000000000000000000000000000000 (j*7) % 128)))))) else (if g < 85 then (if g < 79 then 0 else (if g < 82 then (if g < 80 then 0 else (if g < 81 then (Nat.shiftRight 0xe13800000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)) else 0)) else (if g < 91 then 0 else (if g < 94 then 0 else (if g < 96 then 0 else (if g < 97 then (Nat.shiftRight 0x2e000000000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xacd000000000000000000000000000000000000000000000000000 (j*7) % 128)))))))) else (if g < 147 then (if g < 122 then (if g < 110 then (if g < 104 then (if g < 101 then (if g < 99 then (Nat.shiftRight 0xbcf000000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 100 then (Nat.shiftRight 0x3b0000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xcd1000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 102 then (Nat.shiftRight 0x3f0000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 103 then (Nat.shiftRight 0x480000000000000000000000000000000000000000000000000 (j*7) % 128) else 0))) else (if g < 107 then (if g < 105 then (Nat.shiftRight 0xd92800000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 106 then (Nat.shiftRight 0x420000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0x4b0000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 108 then 0 else (if g < 109 then (Nat.shiftRight 0x510000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)))) else (if g < 116 then (if g < 113 then (if g < 111 then 0 else (if g < 112 then 0 else (Nat.shiftRight 0xe54000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 114 then (Nat.shiftRight 0x450000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 115 then (Nat.shiftRight 0x4e0000000000000000000000000000000000000000000000000 (j*7) % 128) else 0))) else (if g < 119 then (if g < 117 then (Nat.shiftRight 0x530000000000000000000000000000000000000000000000000 (j*7) % 128) else 0) else (if g < 120 then 0 else (if g < 121 then (Nat.shiftRight 0x550000000000000000000000000000000000000000000000000 (j*7) % 128) else 0))))) else (if g < 134 then (if g < 128 then 0 else (if g < 131 then (if g < 129 then (Nat.shiftRight 0x30000000000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 130 then (Nat.shiftRight 0xb0d800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0xc0f800000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 132 then (Nat.shiftRight 0x3c0000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 133 then (Nat.shiftRight 0xd11800000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0x400000000000000000000000000000000000000000000000000 (j*7) % 128))))) else (if g < 140 then (if g < 137 then (if g < 135 then (Nat.shiftRight 0x490000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 136 then 0 else (Nat.shiftRight 0xdd3000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 138 then (Nat.shiftRight 0x430000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 139 then (Nat.shiftRight 0x4c0000000000000000000000000000000000000000000000000 (j*7) % 128) else 0))) else (if g < 143 then (if g < 141 then (Nat.shiftRight 0x520000000000000000000000000000000000000000000000000 (j*7) % 128) else 0) else (if g < 145 then (if g < 144 then 0 else (Nat.shiftRight 0xe94800000000000000000000000000000000000000000000000000 (j*7) % 128)) else (if g < 146 then (Nat.shiftRight 0x460000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0x4f0000000000000000000000000000000000000000000000000 (j*7) % 128))))))) else (if g < 171 then (if g < 159 then (if g < 153 then (if g < 150 then (if g < 148 then 0 else (if g < 149 then (Nat.shiftRight 0x540000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)) else (if g < 151 then 0 else (if g < 152 then 0 else (Nat.shiftRight 0x560000000000000000000000000000000000000000000000000 (j*7) % 128)))) else 0) else (if g < 165 then (if g < 162 then (if g < 160 then 0 else (if g < 161 then 0 else (Nat.shiftRight 0xb4e000000000000000000000000000000000000000000000000000 (j*7) % 128))) else (if g < 163 then (Nat.shiftRight 0xc50000000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 164 then (Nat.shiftRight 0x3d0000000000000000000000000000000000000000000000000 (j*7) % 128) else 0))) else (if g < 168 then (if g < 166 then (Nat.shiftRight 0x410000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 167 then (Nat.shiftRight 0x4a0000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)) else (if g < 169 then 0 else (if g < 170 then (Nat.shiftRight 0x440000000000000000000000000000000000000000000000000 (j*7) % 128) else (Nat.shiftRight 0x4d0000000000000000000000000000000000000000000000000 (j*7) % 128)))))) else (if g < 183 then (if g < 177 then 0 else (if g < 180 then (if g < 178 then (Nat.shiftRight 0x470000000000000000000000000000000000000000000000000 (j*7) % 128) else (if g < 179 then (Nat.shiftRight 0x500000000000000000000000000000000000000000000000000 (j*7) % 128) else 0)) else 0)) else (if g < 189 then 0 else (if g < 192 then 0 else (if g < 194 then 0 else (if g < 195 then 0 else (Nat.shiftRight 0x3e0000000000000000000000000000000000000000000000000 (j*7) % 128)))))))))

private def rules (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 1 then (field 0x31502f402d302b10290027002500231021201f301d401b501970178015a0138011700fa00d800bb009a007a005d005b0059005800580049003a002b001a00090000 0x15c4780199e23c00cd384f00339c278019dc278019bc278019f82f0093f03e0127e0ba024fc0f4049bc0f8073f03e01cdd07c039f41f00e61e07c0298f03e014fc1f00a61e07c019f83e00cc781f0026781f0027e0f8013dc3cf479e4f3d1f1f0f8ff7 j) else (if g < 2 then (field 0x3ff03dd03bd039c037c035b033b031c02fd02de02bf02a00281026202430224020501e601c701a80189016a014b012c010d00eb00c900a700850064004300210000 0x4794e0053794e00535c670029dc6700299e338014de338014fc970049f92e0073f15c0127e2b801cfc570029f86e0093f0dc00e7e1b8014fc8f0049f91e0073f13c0127e27801cfc4f0029f85e0093f0bc00e7e178014fc1f0049f83e00732e43c01cc790f00738e43c014d390f00535c4780399e23c01ce388f00339c478019 j) else (field 0x2860269024c022f021001f101d201b0018f016d014c012a010900e700c600a400840062004200200000 0x3f300395f5801caf9c00e57c80c1caf8818395f083072a5cc70039ae63801cc798e00733cc700399731c00a6b98e00531e638014cf31c00a65ca70039dca700398f29c00e6f29c00e65ca70029dca70029 j)))

private def steps (i : Nat) : Nat :=
  let g := i / 16
  let j := i % 16
  (if g < 3 then (if g < 1 then (field 0x21e01ff01d201b301860169014c012f011200f500d800ac009000640048002c0000 0x2ea131015df8245c1c0ee1d300159f8245c1c0ea62b2054315902998ac8148c5640a25eae0502f5702f01062f5703e2d5402d01062d5403c2b0802b2b0802a01062b0803 j) else (if g < 2 then (field 0x2a102730245021701e901bb018d015f0131010300e400b600980079004c002d0000 0x193d350b8381e2fc122e0e0783e348b8381defc122e0e0773e348b8381daf4d42e0e0763f048b8381d6f8d22e0e0753d350b8381e87c6902a5f8245c1c0e8170702bec8cc0597e09170703bcb8c80587e09170703 j) else (field 0x2530234021501f601d801ba019c017e01600142011400e600b8008a005c002e0000 0x42846d028340f2050251d00bf8e7102fa09b00bd9a7702f251d00bb886f02ea09b00b97e09170703e1f1a45c1c0f77e09170703d9f1a45c1c0f57a6a170703d1f8245c1c0f37c69170703 j))) else (if g < 4 then (field 0x240021101e201b3018401550136011700f800d900ba009b007c005d003e001f0000 0xa4020c2e0e074404185c1c0e80b83808301cf17070106039c2e0e020c073689e80a64e3c014b9072029514e0052681e40a44d3b81478e71028d10de051689e80a24b3a8143907202 j) else (if g < 5 then (field 0x80e07ee07ce07ae078e075e069e05de054e04b3042902cf02af01af00ef002f0000 0x21aa67c0a16a67c0a12a67c0a0ea67c0a729276a2780e4c84086c04920882047a0069fc5c1c198c419c1184399432508c08740489f881f471f069ec5c1c198c419c118439943265d56dcd605400526c4a6804183994419c2613101510910f8e0f054835ab564b4c3b4337056503a4c3840363434111ecaab24e700d613930e100d8d0d0447b2aa88800b4c151294120f1312138a2d384bc939c035808307328833d74ad13d48390b48858281490f810c8091118e110f1312138b838331883382308732ce3c4538513d483908490f810c80924511448f440e438b83833188338230873286490f810c80924711468f460e458b83833188338230873286530106170703 j) else (field 0xe300b300590000 0x498dd210d281c414420ce0cc62e0e49460d1aa00e65046117071ea106 j))))

private def C : Certificate where
  nroot := 84
  bank i := let d := packedClauses i; clauseFrom 8 (d%256) (d >>> 8)
  fromVar := fromVar
  toVar := toVar
  rule i := unpackRule (rules i)
  hints i := let d := steps i; hintFrom 8 8 (d%256) (d >>> 8)

private theorem check0 : Checked (C.check 2) 0 32 := by_table _ _ _ (by rfl)

private theorem check32 : Checked (C.check 2) 32 64 := by_table _ _ _ (by rfl)

private theorem check64 : Checked (C.check 2) 64 96 := by_table _ _ _ (by rfl)

private theorem check96 : Checked (C.check 2) 96 128 := by_table _ _ _ (by rfl)

private theorem check128 : Checked (C.check 2) 128 160 := by_table _ _ _ (by rfl)

private theorem check160 : Checked (C.check 2) 160 167 := by_table _ _ _ (by rfl)

private theorem bound0x64 : Checked (C.check 2) 0 64 := by_halves check0 check32

private theorem bound64x128 : Checked (C.check 2) 64 128 := by_halves check64 check96

private theorem bound128x167 : Checked (C.check 2) 128 167 := by_halves check128 check160

private theorem bound0x128 : Checked (C.check 2) 0 128 := by_halves bound0x64 bound64x128

private theorem bound0x167 : Checked (C.check 2) 0 167 := by_halves bound0x128 bound128x167

theorem impossible {F : Family} (B : Bad F cX (cY 2)) (ep4 : 2=4 → cP ∈ F) (ep : 2=5 → cP ∈ F ∧ cQ ∈ F) : False :=
  rule_out 2 C 166 bound0x167 (by rfl) B ep4 ep

end KWCase2

open FiveSAT FiveAbstract
namespace KWCase3
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 65536


/-- Consecutive 16-bit offsets locate each unsigned integer in a block. -/
private def field (offsets data j : Nat) : Nat :=
  let l := (offsets >>> (16*j)) % 65536
  let u := (offsets >>> (16*(j+1))) % 65536
  (data >>> l) % (1 <<< (u-l))

private def clauseFrom (width : Nat) : Nat → Nat → Clause
  | 0,_ => (0,0)
  | k+1,n =>
    let pair := clauseFrom width k (n >>> width)
    let lit := n % (1 <<< width)
    let bit := 1 <<< (lit/2)
    if lit%2 = 0 then (pair.1 ||| bit,pair.2) else (pair.1,pair.2 ||| bit)

private def hintFrom (r l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | k+1,n => ((n % (1 <<< r)),(n >>> r) % (1 <<< l)) :: hintFrom r l k (n >>> (r+l))

private def unpackRule (n : Nat) : Rule :=
  let a := (n >>> 4) % 1024
  let b := (n >>> 14) % 1024
  let c := (n >>> 24) % 1024
  let d := (n >>> 34) % 1024
  match n % 16 with
  | 0 => .left
  | 1 => .right
  | 2 => .beginWalk
  | 3 => .endWalk
  | 4 => .firstShoulder
  | 5 => .secondShoulder
  | 6 => .fourthShoulder
  | 7 => .ridge a b
  | 8 => .three a b c d
  | 9 => .step a b c
  | _ => .boundary a b c

private def packedClauses (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 19 then (if g < 9 then (if g < 4 then (if g < 2 then (if g < 1 then (field 0x533051404da04a00466042d03f603d603b6037b0340030502ca0293027502570239021b01e501c601a701880169014a012c00f600d600b600960076005600360000 0x6c2e0303d8703016060081b21c0d058180206b8703418060081b4381a0c058040d87034180b0301bb1c8d40f91b8d40f91d0d8682a01036e3a1c0d0540206d474381b0a8040d58e870361a0081b1d0e06c341503581c02072070081c81402072030081c140803010040d5098040e6110081c41e0103a83402073068040fc1a01038502410070301b3188040f3168040f1168040f3158040f1158040ef158040e32180b8582a06 j) else (field 0x69306730653061805df05bf05840549050f04d5049b0463042703eb03b00375033a030202c7028d0253021a01e201c101a0017f0143010800cd00920057001f0000 0x7e310481f2310481e246210f87008069231087c3818034e1f0c81ce240f060200606944c1e0c0400c0df1309030100303644c240f0400c0d1130903c1803037130903c18080345210f06c2e030343220f06c2e03037a44210d85c0606dc88421e0b80c0d7910843c1b0181b910843c1b0b81a1110782c0e02037c44200b038080d7110803c0e02037888401e0b0101a888401e0b0381a08f45a07046a2d03822d0281c11f0f0682c02037e401e0d0580406f4803e1a0b0080da9007c3c160101ad200f8783402035200f8783416036c2e0d03 j)) else (if g < 3 then (field 0x5b305920571053504f904bd04810446040d03ed03ce03930359032002ff02de02bd029c0260022501ea01b1019101710151013100f600bc00830062004100210000 0x4f268340e69241a073c984a240a8180d349c4a240a8180d2c9c4c240a8180d249c4c250a8180d5938984a240301b49c4c25120540d18742a07d0a82c0e7140883814050374502611050140d628130883814068e451981c5208cc0e08ec66071c8a0b038a46200e8640a06ec8c44200c8140d991888401d0281ac8c44200e8640d288436074884260728841207086c120728a0401a090201b62812080240806914090401a0903431f8c40e18e46207f8e462071c620903 j) else (field 0x5e505c405a30567052b04ef04b40493047204510430040f03ee03b2037703560335031402f302b7027b023f020301c8018e016d014c011000d40098005c00210000 0x1649e3303b24f0a81d92d1509c320a03552d1609c320a034f2d160a8320a03665a2c1509c1406b6531881db268c40eb93462074c9a3103ae4d0981d71884c0eb968a44c180481b12d158a44c0903592892c0eb9449607645e1103ae2f0881d92b140942e0803572c140942e0803512c158942e08034b2c158a02e08035e582b1409410068960ac50250b81a99241e0744920f03aa5228120580e06a65428120580e06a25429120580e06925429140580e06b4a852281201c0d3c9a4903 j))) else (if g < 6 then (if g < 5 then (field 0x52a050904e804c7048b046a04490428040703e603c50389034d031302f202d102b00274023801fc01c201a1016501440123010200e100c0009f0063004200210000 0x359747a07a4ba3d03d25d0f81dd351a0a03c0f0367328ec0f39843a0794c21d03ca4f0e81e1278740f28ec3a0794cc60270e8380d84cc64270e8380dd33190c04e1d03632f86c0f193436077c9a1b03c6662f130701a06be6631130701a069a6631178701a06d998c45e260e01b298cba0774c862250d8300d84ba4903be5d2481e12e8d40ef9746a0774923503c25d0b81dd3017890340b035b2a93c0ed964660764aa3303 j) else (field 0x5b705a805a70586054a050e04d2049604750454041803dc03a0037f035e032202e602aa026e024d022c01f001b4019301720151011500d9009e0063004200210000 0x5c01ef368a40f79b0cc5a230a01b69b8cc5a230a01b39b8d85a230a01a39b8d8662d0a01b59948a0794b24503d66e32160882606ca6e35160882606b26e35190882606de631281ef2b8940f79a0c456210901b49b8c456210901b19b8d056210901ab9b8d062210901b5984aa07acc22303d66c30150802206c26c35150802206da5f1081e9298840ef94c4207a4d85e290f8400d7cd868290f8400df9b0d05e290801a1361a0bc521f036b349740f5974a207a4ba5103 j)) else (if g < 7 then (field 0x3fe03dd03bc039b037a03590338031702f602d502b40293027202510230020f01ee01cd01ac018b016a01490128010700e600c500a40083006200410020000f0000 0x3b8d5e007dc3aba03ee1b5b01f70cac00fb85d5407cc66ee03e6317501f30aaa00f984d4807cc1e9803e60b4701f304a280f981d0807cc067803e2337601f118ba00f88bdc407c45adc03e22b6b01f10aa980f884d4407c4229c03e20f4b01f106a400f882d1807c4128803e2074101f1029f00f880cec07c4027203a680f001 j) else (if g < 8 then (field 0x434041203f003ce03ac038a036803460324030202e002be029c027a02580236021401f201d001ae018c016b014a0129010800e700c600a500840063004200210000 0x8d11b200e343aba038b0dae00e248f1a038921c480e247f0a03891cbf00e2452d4038912b300e2442c403890dad80e148714038322c580e0c871203831ec100e0c6ef6038313b400e0c4acc03830faf80e0c32b003fa418701fd1fc280fe8f60807f46af003fa236401fd10b100fe87d7c07f42eaa03f21d5e01f71dc000fb8e5f807dc6ef603 j) else (field 0x440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0x9d2bcf80e74a330039d25c880e744ed0039d12b300e743ebe039d0cac00e64a73803972ace80e5ca736039728cc00e5c931c039711b200e5c42c403970faf80e5c2eaa039127cb00e449b28039125c880e44931c03910eae80e4436b603910cac00e442eaa038f13b480e3c3abc038d23c680e348b16038d20c380e347700038d14b500e344ed003 j))))) else (if g < 14 then (if g < 11 then (if g < 10 then (field 0x440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0xb92fd400ee432b403b90bab80edcc75603b72fd380edc72fe03b70eaf00edc32b203b70bab00ed4bb4c03b32ed280ec4bb4803af2ed300eb4bb4a03ab2ed200ea44ed203a90eaf00e9cb34203a72ace80e9c9f2c03a713b400e9c46c803a70eae80e94af4003a526ca80e8cb74603a32bcf80e8c9b2803a312b300e8c42c403a30dad80e74b34203 j) else (field 0x440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0xcb30d500f2c3ec203cb0bab80f24d76403c930d480f243ec003c90eaf00f242eac03c72fd400f1c3ec203c536da00f14d36003c52fd380f1446ca03c50fb000f1436b803c50bab00f0cbb4c03c12ed280efcbb4803bd32d700ef4c35403bd0cad00ef42eae03bb32d680eecc35203bb1dc080eec46ca03bb0dae00eec32b203bb0bab00ee4c75803 j)) else (if g < 12 then (field 0x440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0xd726ca00f5c972203d724c700f5c770003d71cbf00f5c6ef603d71abc00f54df6a03d536da00f54cf5e03d512b380f5446ca03d335d980f4ccb5c03d30fb080f4c32b403d137da80f44d76403d132d680f4446ca03d10fb000f443abc03d10cac80f3c3ec203cd37da80f34d36003cd31d580f344ed203cd10b180f343ec003cd0cac80f2cd76603 j) else (if g < 13 then (field 0x440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0xed27cb00fb48f1a03ed22c580fb4830e03ed1dc000fac9b2a03eb21c500fa4b74603e92bcf80fa4a73603e926ca00fa48f1a03e921c480fa47f0a03e91cbf00f8cb34203e32bcf80f8ca33003e325c880f8c8b1603e321c480f8c7b0403e31bbd80f74ab3a03dd29cd80f74a33003dd24c700f74830e03dd1fc280f747b0403dd1abc00f5c9f2c03 j) else (field 0x44e042b040803e503c2039f037c03590336031302f002cd02aa028702640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000 0x216418801c2c7b0603858d5e407092ed300e0e5da501c14bb480381996b807031bbe80e06357a01c04cb5a0380986a407011cbf80e02377c01c046af203ff31d600ffc6efa03fd31d580ff4bf4e03fd1dc080ff46ef803fd1abc80ff436b803fb2ed300fe4bb4a03f72ed200fd4bb4c03f32ed280fc4bb4803ef27cb80fb4b74603ed2cd080fb4ab3a03 j)))) else (if g < 16 then (if g < 15 then (field 0x460043d041a03f703d403b1038e036b03480325030202df02bc0299027602530230020d01ea01c701a40181015e013b011800f500d200af008c0069004600230000 0x8d8ee04071935d980e3265ae01c647b08038b9bed4071735d900e2e65ad01c5c7b06038b8ee0407171bbe00e2a69b101c547b0803899a6c0071331d580e26458c01c4c7b0603898ddf0071135d980e2261aa01c447b0803888d5e8070f35d900e1e61a901c3c7f0c03878f60c070f1dc080e1e357901c34d36203868f610070b36da00e1669b001c2cbf4e03 j) else (field 0x460043d041a03f703d403b1038e036b03480325030202df02bc0299027602530230020d01ea01c701a40181015e013b011800f500d200af008c0069004600230000 0x999769407312ed200e5e65ae01cbcc354039792e4c072d33d780e5a65ad01cb4c352039696688072d25c900e5a498f01cb43abc039592e4c072933d780e5263ab01ca4bf4e039495e80072929ce00e524b9201ca4931e039486d7007272ed300e4a5da501c8cbb48039097698071f2ed280e3a5da401c6cdf6a038d9b6d0071b33d780e36458c01c6c831003 j)) else (if g < 17 then (field 0x460043d041a03f703d403b1038e036b03480325030202df02bc0299027602530230020d01ea01c701a40181015e013b011800f500d200af008c0069004600230000 0xa092e4c073f37da80e7e69b001cfcc756039f96688073f28cc80e7e4b9201cfc8714039f8959c073d35d980e7a61aa01cf4a334039e92640073b35d900e7661a901cecb344039d94664073b24c780e76418801cec46ca039c9a6c4073928cd00e72499001cdcd360039b97e9c07372bd000e6e559e01cdca332039b9263c07371fc300e6e216301cd4bb4c03 j) else (if g < 18 then (field 0x460043d041a03f703d403b1038e036b03480325030202df02bc0299027602530230020d01ea01c701a40181015e013b011800f500d200af008c0069004600230000 0xae97698075b2ed280eb25da601d5cbb4a03aa9769807532ed280ea25da601d3cbb4a03a59769807492ed280e8e6fb501d1cdb6803a399ebc07472bd000e8e559e01d1ca73803a393e5c074535d980e8a65ae01d14a33403a292e4c074337da80e866bb201d0ccb5a03a195e80074328cc80e864b9201d0c8b1803a189da4074134d880e8263ac01d04a33403 j) else (field 0x4bc0493046a0441041803ef03c7039f0377034f032702ff02d602ae0286025e0235020d01ea01c701a40181015e013b011800f500d200af008c0069004600230000 0xa43a1b00824e1d0c8041250d864020918742e010484361700827c321700827c2a0b0082642a0b00825c2a0b008264260900825c2609008246110380412e11038041360f028041320f028041210680c0209f0680c02096b35d980ed669b101daccb5c03b598eb0076935d980ed261aa01da4bf5003b39769807652ed280ec65da601d84bb4a03af996b8075f31d600ebe61aa01d7cbf5003 j)))))) else (if g < 29 then (if g < 24 then (if g < 21 then (if g < 20 then (field 0x534050a04e004b6048c04620438040e03e403ba03900366033c031202e802be0294026a0241021801ef01c6019c01720149012000f700ce00a4007b005200290000 0xae330a8041288cc2a010496330a8041248cc2a01049631098041248c4260104922f0880412c8b41e01049a2d078041258b41e0104ae2b068041229047a0104863f1e8041238ec7201048a3b1b8041218e46e0104823b1a80413f1c8d40209e8dc6a0104f4660b00826e33058041228c412010482310480413d188240209b8c4120104d4620900826e2d028041228ac060104f4560300825227128041271187c020928843e0104 j) else (field 0x540051604ec04c20498046e0444041a03f003c6039c03720348031e02f402ca02a00276024c022201f801ce01a4017a0150012600fc00d200a8007e0054002a0000 0xba3d1a83c12e94c7e2d04da5d1188412e8b43e1704ba531083c124904460504ba3f1081412e8b41e0504ca612e8e4132984ba2b04ca612e86c132984ba0d04ca612e80c13197cba2b04c65f2e80c12e8dc6a1b04ba371a8341278ec561704ba4d1c8ac1339743a1b04ba2b0c85c12e934360d04ba390d80c12e8ac1a0304b6592b80412c954a20104ae532880412c93c960104ae4d2580412a93c920104a64d2480412892c920104 j)) else (if g < 22 then (field 0x540051604ec04c20498046e0444041a03f003c6039c03720348031e02f402ca02a00276024c022201f801ce01a4017a0150012600fc00d200a8007e0054002a0000 0xda672f82413498cbe0904c6572682413191c520904be47148241318fc4209049a3f10824135994ba4304d6652e8bc13498cba5904d2632e91413498cba2f04d2632e84413498cba0704de5d2c95c12e944960704ba591e8dc12e8f46e1104ba57218bc12e95c3e1904ba591384412e95c4a1104ae3d1284412e8bc220704d6612e8fc135984ba2d04d6612e81413497cba5504d25f2e8b413497cba2304d25f2e81412e944920504 j) else (if g < 23 then (field 0x42a041303fc03e503ce03b803a2038c03770362034d03380324031002fd02ee02bb02880255022201f801ce01a4017a0150012600fc00d200a8007e0054002a0000 0x3174015ee202b5b8055b580aaa6029a880a29c02f4b016a400ad180528802e8202a7c02cec05c8075994c25d0082e93197cba0105ba330a82c020b746213048041779b4d60b04de67328cc13699cc20b04d665308cc135994c20b04c2552782c13596c8e3304ca5b238cc1329044e1d04c2471482c1368cc2a0b04de6d3482413799cc60904 j) else (field 0x2d902c902b00297027e0265024c0233021a020101f101d801bf01a6018d0174015b014b01320119010900f000d700c000a90093007d00680053003e002a00170000 0x1ea03e74a02f1a4016987c0b4c32059e1f02cb0f816585c0b1c3e058603834a02bfa4015e8640af42e05721902b90b815a80d9d280ac690055e035b4a02aba40166ee02c5d405554014d4805e9802b47014a280ba100b3c0166ec02 j)))) else (if g < 26 then (if g < 25 then (field 0x30f02f502db02c102a7028d027302590248022e021401fa01e001cf01b5019b018a01700156013c0122010800ee00d400c300a9008f0075005b0042003200190000 0x514960541288150496053d28814f492053928814e49205350199d280a6348029792c0a564b029380c96940523a401484063f4a028ed200a323d028a8f40a223d02888d40a1a3d028480c1e940505a40140c6e05031a817f8dc0bec07e69405ef4802 j) else (field 0x23a0220020601f501e401d301c201b101a0018f017e016d015c014b013a012a011a010a00fa00ea00d900c800b700a60095008500750065005500450034001a0000 0x2be6102af97c0aba035b01ac80d5c06aa035301a880d3c06620323018e80c1407dc07c406fc06c406ac06920333019280c7c060e03f203e603820366035a034b01a4d280a8a5102 j)) else (if g < 27 then (field 0x384036403440324030402e402c402a40285026602470228020901ea01ca01ab018c016d014d012e011400fa00e000c600ac009200780067005600450034001a0000 0x9c461f0394421f03a43a1b039c3a1903943619038c3a170384361703f8642e07f0a82c0f2150581dc2a0b03c84c12077098240e30881c0ee110381ec1e0503c83c0a0708340607f0680c0ed66b02b59a40ad66502b598c0ad26b02b49840ad25f02b380d9406c6036101af9940abe6302 j) else (if g < 28 then (field 0x41603f503d403b3039203710350032f030e02ed02cc02ab028a026902480227020601e501c401a30183016301430123010200e100c100a100810061004000200000 0x29934920744964903ae330a81d1198540e58cc2a072466150396310981c91884c0e48bc2207645a0f039a2d0781cb1683c0eb8ac1a0714823d03863f1e81c71d8e40e28ec6e070c723703823b1a81fe391a81fa371a81fa330581ee330581c5188240e08c41207e8c41207b8c41207a8c41207b8b40a0714560303f4560303a44e2503 j) else (field 0x41703f603d503b40393037303520331031102f002d002b0028f026e024d022c020b01ea01c901a90189016801470127010600e600c600a500840063004200210000 0x692f8b40f497c4607a4be0503a2490281fa350781d31f8b40f688c4207687c2e074c420f03fc420503b41e0503ca611c81e5308ac0f2984360794c20d03ca610181e32f8ac0f197c0607b8d43607b8d41a0734722b03ce1d0d81d6190b81cd0d8340f90d80c0eb0680c0ed964ae0764aa5103ae532881d92792c0eb9349607549e4903 j))))) else (if g < 34 then (if g < 31 then (if g < 30 then (field 0x48204500431041103ee03a2035f033c031402f302d202b2029202710250022f020e01ed01cc01ab018a016901480128010700e600c500a400840063004200210000 0x250c858080205f8640407287c04076b3b9280ee260f06020060200822e090f06020040103d0e7e1f03f864162604d6653081e93197c0f30a82c0f1098240f59948607acca2f03d2632c81e9319140f498c5e07a4c61103d2630381ef2c95c0e892c0e07647a3703f46e1103ae431781d70f8640ec89c22075c4a1103bc220703d6611f81eb308b40f59840a07a4be5503 j) else (field 0x625060b05bd05780555051904e504b4048b04590436041c03f903da039e0374032f030302bd026d023a021901f801e001bf01850159011f00dc0098007500280000 0x16b250159288ae884a240381811449448170a8200e07b5928300744b04a170a8200dd2371a0b8040bf0c0400c0205f46e2e01027a37048b8040b6b1b8440ed61702b592c2e0790b8080ec924664a160a81a48ce8c5804a3462c1285c2c1503dadc64a0102749268c58250c8540f6b1a928642c1505804112c67469d16016b92c580764962c03964902ae4b2481fc301003010040d4728960200970c0400c0401035c4c18080180802079c2e1808018080207b5d143207385da01006018080208c858080204 j)) else (if g < 32 then (field 0x79707760756072a070006c40675062705d0058a0543051004dd04a1044a03fb03bf033102fc02800244020801c3015a011300c50089007800690051003000180000 0x65268ac0eb099300e5a2b0c84c12c9405c1004b25715940241006d735964b43209040181164ae2b351a0a0120804592b8acd46828078241009d74b994b25a190501e86592b9a8d0500f03d9280b8541005b2571984ca00b64a032170a8200d64ae2d281306012080302774ae0d2d1309030150459189405c2a080374964d4682d1409848190b0541409040181f3f2c8c42a5005e92c9a8d05a28138642c0a048200c0db249260b8541006b24d280b8541006b24d281205c2a0803d92f1689c48190c05c2a0b0502e865934188a01e0c03d9269205412080381811649a0f180b8540d6b0196032c1c055c960e03962c02a24b02 j) else (if g < 33 then (field 0x6d3065b061505c8057b054f04e604bd04890455042303e803b7037d033a02fe029f0250021c01e801d201b3019c017c01520129010900e000ae0073003700170000 0x49a8cc622f140843e1e0e05c1e0806c48b4bc340f058080fc910682e150600c0208ec7205220d85c2a0c0440472360c027d1d8e48836190b8582a0c0282f7170a804091237170a8040b1a37170a8040bb8d45c2a0102ee35048f05c2a06d8b830100102ec5c1808030040db170602410060081f2874360f1a0581b50e86c1e6215060280a01054b98c362809028080208bb0d920301605a70e86c301605b8400ba170801d61002ac301603be2b0c00812b018602c09586c3007586c300204ac36180b00816b0d8602c0c010361158743618060356190801d61302 j) else (field 0x79a077a07650744071d06ed06a7062c060205990579054f052f050604d404a20457042403f203b70373034a02fd02af0269022401d50181012400bb008900450000 0x3d198200e42005445c10039280f02009250210f0200b123f880f03c160203eb04990b044210d860261208034180dd2091e040132824d458221087c36180a84c1778242007ac5e10030242090801c20917040121049085c1005e413021b0a8166045e210f8702e08046310824843005c412421704017104988842e0803622104988842e0803ca096904013110824c456210b8201194a63110824bc2e0804749bc126221068240f7c6209210f8701a07e93197c12421f06824112421f0e06830170b0201325e210f87034180b858100aca092f1087c381a0c05c2c0805fa091a0b0540b7d0a2c3c1b0400c0f94924c170b0541007 j)))) else (if g < 36 then (if g < 35 then (field 0x53d051c04f204bf049e04860465044e041b03df03ac0382034f0325030d02da02b00291027a023f022701da01c20175014a012000ec00b900860063002e00170000 0x1acc20403d66108010135984200a0202e101bf00f087c0b49842007b8a80b49846c100202e9308d82006020361058b8581005c2031c0d813498472360c02e10f8d0300984a205847e401e0d01708fc5a3c04c858080758580b3874008c44050359a1014ed2682e8441e050102359640a7682e850220a0280811d26105920136984165a04e930954164805da61059688c0bacc20b2d118168e610581c6cc2470596817d08017a3702 j) else (field 0x747071606d2069f066c0643062205e605c505ad0568052c04de0490043003d9035e032302ba0287021501ac0182011000d5009a008f007800600048003900210000 0x467c58280b816f9f45a24581e0a81e4cf8b02c1502c92c0b8582a05d4803e1e02692c8580f4140803e0f0581ab8f4d007445405a0a0401f0f03c1607a6492c0b8582a06d05e241007c3c0f05822f9a0a0401f0f03c1608be6828120803e1e0782c0e0aab3a9b140902e160a81c13acbe6c34150a048200f8581e0b03836308b41981e0c036d3597ca8501f0f05c2c150602f58bca03c0b02ed3597ca8501f0f05c2c150803019b4d65f2a0f8782e160a830080bda6b059901369accb468d3f0a83e170b054080cc634fc210f8100d69a0903c0f0581a80fe0502a20502d20502c203840805847a0403 j)) else (if g < 37 then (field 0x55a05410528050f04f604dd04c404ac0494047c04640431040703d603a503720341032a02f802d802a5026902460225020401da01a5016a0140010500c900840000 0x3243e058a1f029d28814e87c0a5c3e05061f02ee3502ee1702d63d02d23d02d468280f03c0b90c4360c0244b056280b817e22100581c0b047c3c1a0b01681208038180b78ac0b2180b8582a05b43c1603842e160782c0b04630a210f0580d0b0f0580e08f45407003c1603803c0f05812163f200f02c0bfc28803c170a81a00f83c16049da4d05d0883c0d0e28441e0d85c0d162d141e0b8582a07cafc35160a844200f8782e1509810060e j) else (if g < 38 then (field 0x30502f902ee02de02ce02be02ae029e028e027e0271025a021d01fd01dc01c601a6017d0167014d0133011900ff00e500cb00b10097007d0064004b003200190000 0x1e03c07440734072407140674065c060c07c03e0780a74d22f2c158780de0b83c07ac5c1e03f0580ae0f0580f3170782c0990b0150cde054332814fcd20517378145cd605173281454d20513348143cd605c63d02d135816887c0b34d2059a1f02 j) else (field 0xaf00af00a200920085007700670059004b003d00310027001a000d0000 0x48068c06a03000d380c603300ca03a0300e406e03101 j)))))))

private def fromVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 3 then (if g < 1 then (Nat.shiftRight 0xad036847413a05d01e843c11e04f017807c31914c86644b215906c88e42720b903c887423a09d02e80f443611b04d816c07601f (j*13) % 8192) else (if g < 2 then (Nat.shiftRight 0x62da16e076c3b41db07d03e41f1cc0d605b01d819c0ae03702780bc03e063829c0ce09702b80dc11e04f017807c18d0a6833425a (j*13) % 8192) else (Nat.shiftRight 0x66cc8e5c7313969cd2e6172cb9a3cc1e58f2e1d50eb47523b09d64ea2760bac5d42ec0f587a83d70da86da3691b84db26d13705b (j*13) % 8192))) else (if g < 4 then (Nat.shiftRight 0x89d34ea9750ba65d51ea0f4c7a70f2879a3c91e84f327913d05e62f217a07cc3e41f3c66532e998ccb6664b2e598acb5669b30d9 (j*13) % 8192) else (if g < 5 then (Nat.shiftRight 0x6ce4971cb915c6ae53721b8cdc91e38f2278d3ca5e42f197947c83e31f1e3529a74d4669b3525a72d4569ab54da86d336a474e3a (j*13) % 8192) else (Nat.shiftRight 0x2731358b6c4b62bb11d899c5ae25715b88dc59e24f15788bc63e29f10f878e4a71d3919c (j*13) % 8192))))

private def toVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 100 then (if g < 50 then (if g < 25 then (if g < 12 then (if g < 6 then (if g < 3 then (if g < 1 then 0 else (if g < 2 then (Nat.shiftRight 0x15060001000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x16070002000000000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 4 then (Nat.shiftRight 0x24001a0b00000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 5 then (Nat.shiftRight 0x17080003000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x25001b0c00000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 9 then (if g < 7 then (Nat.shiftRight 0x28001e0f00000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 8 then (Nat.shiftRight 0x2e000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x18090004000000000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 10 then (Nat.shiftRight 0x26001c0d00000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 11 then (Nat.shiftRight 0x29001f1000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x2f000000000000000000000000000000000000000000000000 (j*8) % 256))))) else (if g < 18 then (if g < 15 then (if g < 13 then (Nat.shiftRight 0x2b00211200000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 14 then (Nat.shiftRight 0x31000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x34000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 16 then 0 else (if g < 17 then (Nat.shiftRight 0x190a0005000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x27001d0e00000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 21 then (if g < 19 then (Nat.shiftRight 0x2a00201100000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 20 then (Nat.shiftRight 0x30000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x2c00221300000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 23 then (if g < 22 then (Nat.shiftRight 0x32000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x35000000000000000000000000000000000000000000000000 (j*8) % 256)) else (if g < 24 then 0 else (Nat.shiftRight 0x2d00231400000000000000000000000000000000000000000000000000 (j*8) % 256)))))) else (if g < 37 then (if g < 31 then (if g < 28 then (if g < 26 then (Nat.shiftRight 0x33000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 27 then (Nat.shiftRight 0x36000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)) else (if g < 29 then (Nat.shiftRight 0x37000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)) else (if g < 34 then (if g < 32 then 0 else (if g < 33 then (Nat.shiftRight 0x3800000000000000000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)) else 0)) else 0)) else (if g < 75 then (if g < 62 then 0 else (if g < 68 then (if g < 65 then (if g < 63 then 0 else (if g < 64 then 0 else (Nat.shiftRight 0x3900000000000000000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 66 then (Nat.shiftRight 0x6b48003b000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 67 then (Nat.shiftRight 0x6e4b003e000000000000000000000000000000000000000000000000000000 (j*8) % 256) else 0))) else (if g < 71 then (if g < 69 then (Nat.shiftRight 0x714e0041000000000000000000000000000000000000000000000000000000 (j*8) % 256) else 0) else (if g < 73 then (if g < 72 then 0 else (Nat.shiftRight 0x74510044000000000000000000000000000000000000000000000000000000 (j*8) % 256)) else 0)))) else (if g < 87 then (if g < 81 then (if g < 78 then 0 else (if g < 79 then 0 else (if g < 80 then 0 else (Nat.shiftRight 0x76530046000000000000000000000000000000000000000000000000000000 (j*8) % 256)))) else 0) else (if g < 93 then 0 else (if g < 96 then 0 else (if g < 98 then (if g < 97 then (Nat.shiftRight 0x3a00000000000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x6c49003c000000000000000000000000000000000000000000000000000000 (j*8) % 256)) else (if g < 99 then (Nat.shiftRight 0x6f4c003f000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x8e00785500000000000000000000000000000000000000000000000000 (j*8) % 256)))))))) else (if g < 150 then (if g < 125 then (if g < 112 then (if g < 106 then (if g < 103 then (if g < 101 then (Nat.shiftRight 0x724f0042000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 102 then (Nat.shiftRight 0x91007b5800000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x9800825f00000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 104 then 0 else (if g < 105 then (Nat.shiftRight 0x75520045000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x94007e5b00000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 109 then (if g < 107 then (Nat.shiftRight 0x9b00856200000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 108 then 0 else (Nat.shiftRight 0x9f00896600000000000000000000000000000000000000000000000000 (j*8) % 256))) else 0)) else (if g < 118 then (if g < 115 then (if g < 113 then (Nat.shiftRight 0x77540047000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 114 then (Nat.shiftRight 0x9600805d00000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x9d00876400000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 116 then 0 else (if g < 117 then (Nat.shiftRight 0xa1008b6800000000000000000000000000000000000000000000000000 (j*8) % 256) else 0))) else (if g < 121 then (if g < 119 then 0 else (if g < 120 then 0 else (Nat.shiftRight 0xa3008d6a00000000000000000000000000000000000000000000000000 (j*8) % 256))) else 0))) else (if g < 137 then (if g < 131 then (if g < 128 then 0 else (if g < 129 then 0 else (if g < 130 then (Nat.shiftRight 0x6d4a003d000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x704d0040000000000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 134 then (if g < 132 then (Nat.shiftRight 0x8f00795600000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 133 then (Nat.shiftRight 0x73500043000000000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0x92007c5900000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 135 then (Nat.shiftRight 0x9900836000000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 136 then (Nat.shiftRight 0xa4000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)))) else (if g < 143 then (if g < 140 then (if g < 138 then (Nat.shiftRight 0x95007f5c00000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 139 then (Nat.shiftRight 0x9c00866300000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xa7000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 141 then (Nat.shiftRight 0xa0008a6700000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 142 then (Nat.shiftRight 0xab000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xb0000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 146 then (if g < 144 then 0 else (if g < 145 then 0 else (Nat.shiftRight 0x9700815e00000000000000000000000000000000000000000000000000 (j*8) % 256))) else (if g < 148 then (if g < 147 then (Nat.shiftRight 0x9e00886500000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xa9000000000000000000000000000000000000000000000000 (j*8) % 256)) else (if g < 149 then (Nat.shiftRight 0xa2008c6900000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xad000000000000000000000000000000000000000000000000 (j*8) % 256))))))) else (if g < 175 then (if g < 162 then (if g < 156 then (if g < 153 then (if g < 151 then (Nat.shiftRight 0xb2000000000000000000000000000000000000000000000000 (j*8) % 256) else 0) else (if g < 154 then (Nat.shiftRight 0xaf000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 155 then (Nat.shiftRight 0xb4000000000000000000000000000000000000000000000000 (j*8) % 256) else 0))) else (if g < 159 then (if g < 157 then (Nat.shiftRight 0xb5000000000000000000000000000000000000000000000000 (j*8) % 256) else 0) else 0)) else (if g < 168 then (if g < 165 then (if g < 163 then 0 else (if g < 164 then (Nat.shiftRight 0x90007a5700000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)) else (if g < 166 then (Nat.shiftRight 0x93007d5a00000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 167 then (Nat.shiftRight 0x9a00846100000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xa5000000000000000000000000000000000000000000000000 (j*8) % 256)))) else (if g < 171 then 0 else (if g < 173 then (if g < 172 then (Nat.shiftRight 0xa8000000000000000000000000000000000000000000000000 (j*8) % 256) else 0) else (if g < 174 then (Nat.shiftRight 0xac000000000000000000000000000000000000000000000000 (j*8) % 256) else (Nat.shiftRight 0xb1000000000000000000000000000000000000000000000000 (j*8) % 256)))))) else (if g < 187 then (if g < 181 then (if g < 178 then 0 else (if g < 179 then 0 else (if g < 180 then (Nat.shiftRight 0xaa000000000000000000000000000000000000000000000000 (j*8) % 256) else 0))) else (if g < 184 then (if g < 182 then (Nat.shiftRight 0xae000000000000000000000000000000000000000000000000 (j*8) % 256) else (if g < 183 then (Nat.shiftRight 0xb3000000000000000000000000000000000000000000000000 (j*8) % 256) else 0)) else 0)) else (if g < 193 then 0 else (if g < 196 then 0 else (if g < 198 then 0 else (if g < 199 then 0 else (Nat.shiftRight 0xa6000000000000000000000000000000000000000000000000 (j*8) % 256)))))))))

private def rules (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 11 then (if g < 5 then (if g < 2 then (if g < 1 then (field 0x360033d032b031a030902f902ea02c502a0028e027d026c025c0252022e020a01e601c201b2018f016c01490126010300e000d100af008d006c004a002900090000 0xa723c877109cbf2e5f0f2f07af0edf4749d0f5193a2e87a884e9f974f87a783e7ede86c9b07e246c9b07e246c5b07e246c3b07e207df0ea3a0fc51d2741f893a2e83f18743d07e28e87a0fc45d0f41f883ef0f23c0fc43c2f03f11e1781f88783e07e23c1f03f13c1f03f1f7 j) else (field 0x28d026c024b023b022e020901f701e501d401c301b301a401920180016f015e014e01420130011f010e00fe00ef00cb00a70085007300610050003f002f00240000 0x15a4791b89d23c8dc48f3c6ded326c973134cbc332f8d97a5cbc4ebc9b79a69e19a7c6d3d2e9e279e6de1597e6cbd1e5e175e2dbd2d1b42f452d0f42f44b42f0b7132d3c2b4fcda7a3d3c2f3db79391e43d8 j)) else (if g < 3 then (field 0x336031402f302e102cf02be02ad029e02940270024d023c022b021c01f801d401b0018e017d016c015c014e0129010500e200bf00ae009d008e006a004600220000 0x23c4f03d89e0f81ec4c78f09e3f2f1f0f8f0f9fd7a598e61d8c730ec371e997b1cbe1b7b1aa6a1e8a9a96a1e8a5a8ea1e8c6a9a86e3d34f63a7a1e786deb32aca731632aca3b16655946e2aca728dc7665ea72f46de6695a47a26693a47a25693a47a31a4791b8 j) else (if g < 4 then (field 0x31e02fb02d902c802b702a6029702740251022e020b01ea01c901b801a90184015f013d011c010a00f800e700d600c700bb009a007a006800560045003400250000 0x34e4790f45391e43b1e9c7d2e3d8f1f0f3f1c5711e8e389e23d16713c47a2ae2788f46713c4763388f23b1d9c7a3cf69c370bc8ace1b85e45384f13b19c2789d89a71e19c7c6e3d2f1e4f3cebd707c1763707c176265c78571f9b8f47c78bcfa3c4f07c8 j) else (field 0x39c0379035603350324030102df02bd029b02790257024602350227020601e501c401b301a2019201850160014f012b010700e400c1009e007c006b004600230000 0xdb07c1b51760f836a3b07c1b314f87e715c47519c4f11cc5713c47315c4791cc4f11e47315c4751cc7ae1f4f0f1cbee1784e63709e2731784f1398edc3e5e1e4f1e72fab86e0f88c7c3d3c1f03e44bc1f03e46783e07a8af07c0f513e07c1ea2783e0798e7c3dc725c8f238e5390f469c9721e8 j)))) else (if g < 8 then (if g < 6 then (field 0x2dc02db02db02b902a8029702860277025402310220020f01ff01dd01bb01a9019801870177015301310120010f00ed00cc00ab009a0089007a006d004800240000 0xf31ac6331f987dac3dce1f8d3ed8ae29a8d714e5351ad87b5c3d4e3f30dc3331cc338ccc4f30f9d87adc3cce3d6c4f12e45b13c4b31ed87b3c3eb0bc2b31d8571598bc2b8acc7761eaf0f569eb2f6d8760f88ad83e0dc89d83e0dc8 j) else (if g < 7 then (field 0x3c803a90387036603460327030502e402c202a102820260023f021f020101df01be019e017f0161013f011e00fe00df00c1009f007e005e003f0021000400020000 0xf41d80331c87600cce43b0066e43b0067c87600cc3c0f80331e07c0198741f00663a0f8033741f00661b07c0198d83e00ccd83e00cf60f80330f03e004c781f0026781f0026f03e004fc0f80130e83e004c741f0026741f0026e83e004fa0f80130d83e004c6c1f00266c1f0026d83e004f60f8013f07c009e j) else (field 0x41f03fd03db03ba0398037703560335031302f202d102b0028f026d024c022c020c01ea01c901a90189016701460126010700e500c400a400850063004100200000 0x4b30d80331cc3600cce51b00a71a46c019cd23600cd691b0066748d80338ca3600ce651b0066b28d80333946c019cd136014d344d80339a26c019da26c019ba26c019a649b0067324d8033b24d8033724d80332d0b600cd685b0067685b0067d0b600ccb22d80335916c019d916c019f22d80331c876014c741d80333a0ec019ba0ec019 j))) else (if g < 9 then (field 0x41d03fc03dc03bc039a037903590339031802f602d502b50296027402530233021401f201d101b101920170014f012f011000ee00cc00aa00880066004400220000 0x19c274019dc274019bc274019a649d0067324e8033b24e8033724e80335c1740299705d0066b82e8033b82e8033f05d006659174019ac8ba00cec8ba00cf91740198f03d0066781e8033781e8033f03d0066390f40199c87a00cdc87a00cf90f4019a661b00a63986c029c6a1b00669a86c01996a1b00663a86c019c661b00669986c019 j) else (if g < 10 then (field 0x41f03fe03de03bf039e037d035c033a031a02fb02db02bb029b027b025b023b021901f701d501b30191016f014d012b010a00e900c700a600850064004300220000 0x5e13900e6e53900e7ca7201cee13900a6f09c80533a4e40298e53900a6e53900a7ca72014fc172024fc17201cfc172014fc0f2024fc0f201cfc0f2014d330e80531cc3a014d390e80332e43a00cc790e80334cc3a00ccb30e80331cc3a00ce711d00a6788e80538e23a00ce711d0066788e803399474019aca3a00cce51d00669c274019 j) else (field 0x41903f703d703b80396037403540332031302f202d202b0028f026e024c022c020b01ec01cc01ac018c016a01480128010900e700c500a300810060004000210000 0x13c4b201ceccb201cf9964039b625900a678964029d99640298e65900a7ccb2014de15900e7655900e758564029ec2b2014de15900a659564029d95640299cab2014f9564029f8364049f8364039f8364029ae23900e6788e4039b98e4039f31c80735c472014cf11c80531d472014cb31c8053398e4029b98e4029f31c8053b84e4039 j))))) else (if g < 17 then (if g < 14 then (if g < 12 then (field 0x422040103e103c203a0037f035f0340031e02fc02da02b90297027502530233021301f101cf01ad018b016b01490129010900e700c600a500830062004200220000 0x2781f0033781f0033f03e00663a0f80199d07c00cdd07c00cfa0f8019e631900a758c64029ce31900a7338c80532ce32014db14c80735c53201cecd3201cdcd3201cf314c80536c532014d714c80532cd32014ecd32014c734c8053734c8053b2cc8073cc332014f619900a770cc80534cb32014d659900a7659900a6e59900a6d8964039 j) else (if g < 13 then (field 0x422040003de03bc039a037803570336031402f302d202b1028f026e024d022c020a01e901c901a90187016601460126010400e300c300a400820061004100220000 0x23c878019c6a1e00669a87801996a1e00663a8780199e23c014e691e00a71c478019ce23c00cd711e0066788f00338d23c00ce691e0066b48f00333a478019a709e0067384f0033b84f0033784f00334d13c00ce689e0067689e0066e89e00665c178019ae0bc00cee0bc00cfc1780199685e0066b42f0033b42f0033e85e00663c0f8019 j) else (field 0x41303f103d103b20392037203520330031002f102cf02ad028c026c024d022c020c01eb01ca01a80188016901480128010800e800c800a800880066004400220000 0x4b4ad0053b4ad0053e95a00a7e0da0127e0da00e7e0da00a6b88e8039ba8e8039f51d00735c474014cf11d00533a8e8029ba8e8029f51d0053b84e8039ba4e8039dc274014de13a00a63a4e8029ba4e8029f49d0053394e8029f82e8049f82e8039f82e8029f81e8049f81e8039f81e80298f21e00a71c878019a721e00665c878019 j))) else (if g < 15 then (field 0x42103ff03dd03bb039b037903570335031502f302d302b2029202710250022e020e01ee01cc01aa018a016b01490127010600e600c400a500840064004200210000 0x11d634014db14d00735c53401ced53401cf314d00536c534014d714d0053b54d00531d534014dd534014f619a00e7699a00e7b0cd0053b8668029a699a00a7699a00a6e99a00a6d89680399e25a00e76a5a00e7d4b401cdb12d00533c4b4014d6a5a00a76a5a00a63a968029f52d0053d8568039da568039d615a00a7b0ad005378568029 j) else (if g < 16 then (field 0x41d03fd03dd03bb0399037903570335031302f102d102b202900270024e022d020c01eb01ca01aa018b016a014a012a010a00ea00ca00aa00880066004400220000 0x1f06e0073f06e00535c47801ccf11e0073791e00739c478014d711e00533c478014d391e0053791e0053f23c00a6398f0029bc4f0039ce13c00a7709e0053784f0029ce278014d713c00a6f13c00a7e278014ce53c00a7e0bc0127e0bc00e7e0bc00a7e07c0127e07c00e7e07c00a798c68029d631a00a738c68029a6b1a00a65ac68029 j) else (field 0x41a03fa03d803b70396037403540334031302f202d002ae028e026f024d022b020901e901ca01a80186016501450126010500e400c300a100810062004100200000 0x2f19c00e798670029ec338014ee19c00a69c670029dc670029bc670029cd338014e659c00a6d89700399e25c00e7725c00e7e4b801cdb12e00533c4b8014d392e0053b92e0053f25c00a65a9700299665c00a7b0ae0073b8ae0073f15c00e7b0ae005378570029ce2b8014cb8ae0053b8ae0053f15c00a6b4ae005359570029f8370049 j)))) else (if g < 20 then (if g < 18 then (field 0x41d03fd03dd03bd039d037d035d033d031d02fd02dd02bb0299027702560234021301f101cf01ad018d016d014b0129010700e600c600a600840062004100200000 0x1f15c0093f15c0073f0dc0093f0dc0073f13c0093f13c0073f0bc0093f0bc0073f07c0093f07c0073cc638014eb18e00539c638014e731c00a65cc70029ae638014c798e00536c53801cd714e0073b94e0073794e0073cc538014db14e00535c538014e729c00a7729c00a6f29c00a69aa70029a669c00a7b0ce0073b8670039dc670039 j) else (if g < 19 then (field 0x40003e303c603a9038c036f03520332031202f302d302b40292027302520232021101f101cf01ae018c016b01490127010600e600c600a600860064004300210000 0xfe400cd7ea0066bed00335f98019afac00cd7ce0066b6606066ae606066bcc0c0cd5ca0c0cd7941819a96486066bc90c0cd4e446066ae446066ab2130335b21303356c73001cf639800e6b8e60039dc73001cdb1ac00733c6b001cde35800e7e2d80127e2d800e7e1d80127e1d800e6b8ce0039dc67001ccf19c007378ce0039 j) else (field 0x3e603c503a50385036603460327030802e602c502a502840267024a022d021001f301d601b9019c017c015c013a011800f800d800b9009900770057003a001d0000 0x339018395b901839579018395f203072af103072be2060e57c20c1caa7043072a78218395782183959c08c1cafd800d57dc006abf900355fa801aafb400d57e6006abeb00355f3801aada8141aaba8141aaa690506aa5a4141aada4141aaba4141aaf4828355742283554d04a0d56d04a0d57f80066bf600335f70019a j))) else (if g < 21 then (field 0x3d903ba039a037a035b033b031c02fc02dc02bb029d027c025e02400222020401e301c501a60186016601480128010800e800cb00ae009100740057003a001d0000 0x174a2162be106162be301162af1422c57c20a2c57c80c58af840c58af801c58a9d5801c57d60071539b0038af6c00e2bbb0038af9c00e2bb70038a9c9841c57a610715e6060e2be1060e2be3010e2be30438af841438af840c38af801c38aff000e57ec0072bee00395fa801cafb400e57e60072beb00395f3801ca j) else (if g < 22 then (field 0x40f03ee03cd03ac038b036a03490328030702e702c502a30283026302430223020301e101c101a10180016001400120010000df00c000a1007f0060003e001f0000 0x46e60462a367023151b29118adc4068c55e203462b7021a3153c10d18acd4c04c54f4c04c5538b013154d2c04c54f2c04c54eac04c54dac04c57c6084c54d8c84c55383113153a311315f08313159c18498af881498af841498ada41498af801c98aad5402c55ea8058ab7500b152e3402c55e68058a965a0162adb402c55b29058a j) else (field 0x232021501f801d801b80196017401520130010e00ec00ca00a800860064004200210000 0x3f700315f78018af881c18af841c18a86dc0862a1e68218a86d60862a1e38218a86ce0862a1b19218ab6106862ab841a18a968a1862a7840e18ad6007862a376023151ba8118a j))))))

private def steps (i : Nat) : Nat :=
  let g := i / 16
  let j := i % 16
  (if g < 16 then (if g < 8 then (if g < 4 then (if g < 2 then (if g < 1 then (field 0x2540230020c01e801c401a0017c01580134011000ec00c800a40080005c00380000 0xd1388c002d0388c002cf388c002ce388c002cd388c002cc388c002cb388c002ca388c002c9388c002c8388c002c7388c002c6388c002c5388c002c4388c002c3388c002c2008be388c003 j) else (field 0x26f024a021101ec01c7018e01690144012000fc00d800b40090006c004800240000 0x4f560bb00a6d4e1825d17e07352e8bf029a1745f814ce9c304ba2fc0e645d17e05312e8bf02da39ad102d939ad102d839ad102d739ad102d639ad102d539ad102d439ad102d339ad102d239ad102 j)) else (if g < 3 then (field 0x2780253021a01f501d001ab01860161013c011700f200b90094006f004a00250000 0xd39745f8169a9c304ba2fc0f4a5d17e05a42e8bf02b8b117b015c16cbbc0ad0c45ec055e622f602aeac1760155988bd80a9d4e1825d17e074d2e8bf02a61745f815256cbbc0a90b05d8053e5b2ef02 j) else (field 0x28c0253022e020901e401bf019a01750150011700f200cd00a80083005e00250000 0xf3d38609745f81f98ba2fc0bca5d17e05dc8530802ea429840173214c200b96f65fe05c38530802de538609745f81eecba2fc0b745d17e05b87e30202dbbd97f816c1f8c080b534e1825d17e07a82e8bf02 j))) else (if g < 6 then (if g < 5 then (field 0x281025b0235020f01e901c3019d01770151011700f200cd00a80083004a00250000 0x1164d98c014572862605104d98c0143f28626050a4d98c014272262005054d98c01413226200500538609745f81ffcba2fc0bfc5d17e05fb9431302f9ca189817aa9c304ba2fc0fd25d17e05e82e8bf02 j) else (field 0x274024e0228020201dc01b60190016a0144011e00f800d200ac0086006000260000 0xbf694cb00af4a532c02bb694cb00aeaa532c02c8698c880b17a632202c4a98c880b0fa632202c1e98c880b01a632202bfa98c880af5a632202bba98c880aeba6322028de9c304ba2fc0e362e8bf02 j)) else (if g < 7 then (field 0x30002da02b4028e0254021a01e001a6016c013200f800be00980072004c00260000 0x90ab4cec0a41ab33902902a4cdc0a3fa70c12e8bf038fa98c88ba2fc0e3da70c12e8bf038f298c88ba2fc0e3ba70c12e8bf038ea98c88ba2fc0e39a70c12e8bf038e298c88ba2fc0f16a532c02c4694cb00b0ea532c02c1a94cb00b00a532c02 j) else (field 0x2b0028a0264023e021801f201cc01a60180015a0134010e00d4009a006000260000 0x948022f80a51008be02940022f80a4f008be0293ad0d140a4db234302932bccf40a4bad33b0292ad0d140a49ab33902922a4cdc0a47a70c12e8bf0391a98c88ba2fc0e45a70c12e8bf0391298c88ba2fc0e43af33d02 j)))) else (if g < 12 then (if g < 10 then (if g < 9 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x988022f80a61008be02980022f80a5f008be02978022f80a5d008be02970022f80a5b008be02968022f80a59008be02960022f80a57008be02958022f80a55008be02950022f80a53008be02 j) else (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x9c8022f80a71008be029c0022f80a6f008be029b8022f80a6d008be029b0022f80a6b008be029a8022f80a69008be029a0022f80a67008be02998022f80a65008be02990022f80a63008be02 j)) else (if g < 11 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xa08022f80a81008be02a00022f80a7f008be029f8022f80a7d008be029f0022f80a7b008be029e8022f80a79008be029e0022f80a77008be029d8022f80a75008be029d0022f80a73008be02 j) else (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xa4cba2fc0a922e8bf02a44ba2fc0a902e8bf02a3cba2fc0a8d2e8bf02a30ba2fc0a8b2e8bf02a28ba2fc0a892e8bf02a20ba2fc0a87008be02a18022f80a85008be02a10022f80a83008be02 j))) else (if g < 14 then (if g < 13 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xa90ba2fc0aa32e8bf02a88ba2fc0aa12e8bf02a80ba2fc0a9f2e8bf02a78ba2fc0a9d2e8bf02a70ba2fc0a9b2e8bf02a64ba2fc0a982e8bf02a5cba2fc0a962e8bf02a54ba2fc0a942e8bf02 j) else (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xad4ba2fc0ab42e8bf02accba2fc0ab22e8bf02ac4ba2fc0ab02e8bf02abcba2fc0aae2e8bf02ab4ba2fc0aac2e8bf02aacba2fc0aaa2e8bf02aa0ba2fc0aa72e8bf02a98ba2fc0aa52e8bf02 j)) else (if g < 15 then (field 0x10ab0f090dcb0b8c094e08b2073b05ec0335015a012000e600ac0072004c00260000 0x5c68c1fa0901c1b03a0c5ac1e6b88e2002706e2677eba5e2d22d2085a8841d80e5ae92212125b29e2322077c0117cb265cb46482b722408302c070740e8296a871ada287baf979b38b08216a210760396ba48848045f2c9972d19208571182d0e81d0a807110f60e0f50a35444ad50480e063b8082d8032d30c3581403b631514c1113f0e55c138042d4420ec072d749109092d94f119008be613256032f5932e5a3241d802e0b4361181a01c483fc544042cd5d1ab581603828b6814b5444d79ac5d54848d143dd945699c589a0be80cb4cfc39410b51083b420b613044424b653c468022f980cbd84c9476287038034370c8d24ccd28ba2fdf0cc564cb8224884160a42984c038907f8787f059aaa356b02c07029dd0416c0396bb28ac2f0a0a6088248840045f2b991ab19689d71182c0e81c0a807110f60e0f50a35344ad55c1376314f072d749108082d84c110008be5632d5732311ae2305a1d03a1500e221ec1c1ea146a8895aa0901c0c7700e5ae045a4186b0b827092212781b819070284462642e125b2105b0085a8065a6d45f8d05f4c62a29e23498222841da7e1ca0117cb4648b265cc264ac065e4724420b45214c2601c483fc3c3f82cd591ab59945680cb4cfc39420b613044424b653c4697850830d601cb5d24424022f964cb968c9180cbd84c9462d0008be2e8bf03b3c022f8ba2fc0ece2e8bf008be03b34ba2fc022f80eb82e8bf02adcba2fc0ab62e8bf02 j) else (field 0x159913aa129411950f560ebb0d410bc709ad07cf067d053f051904e303a800da0000 0x1789a1cc9218c1a01cb8688ac6802cdf1dab806600028b9864b7d4c4a0a8e0dd465cae1ac24b6420b6284c7a8086a7883d3c47930454022fa68cae64cd467be0f89c0c88a2918e1f18a1c189323493334a3534b3634c2e8bf99335833327c3310ef6165b656700a82584f0b44e32a5c3312a3d92e3ea0e5ae922191e667206521b3c8e0f48a0c416038806488864c14d91d2b7c6200060b7810b50740607cdae2873dc8625083c06e22834f000cb4e186f4fc3a0c8d24ccd28022f9f4c9df0cc4ba2fde8c99e4cc077d170d1158d0140cf859bdbb5704b8fb49995045d2f0346330004f0b6325be4e702ea32f3062b404320e5ae9221a2c5b8d82fc305bce431a4a7920117d246692665427743b0cd0c4001342d8d170141c13b8d0cb18a511128396ba48868b16e360bf0c16f390c6929e48045f4919a4999509ef0310001300e345c0165b6ee342a825c590d4587902e5ba105b0526fcde30a982294444a0e5ae9221a125b29e23a2c5b8d82fc305bce431a0117d1e667246692665437bd0cc00054038c96f8516d3a8cba9092d010c8396ba48868496ca788e8b16e360bf0c16f390c68416c2608a0b96eb78c28045f47999c919a499950c5aa0901c8a1ec2105a1878ac62a2105b098222246be0c5ac8e200270702677ad22d60117cc264ac065e23bf12c35924319611915918951180c16f0b96e8416c5098f4f98e4e98d390c7378c32608acc99a887882878605c099de87ddd81ca1082c1283a0d81c1216c1016b0f16a68bc15f2f2662f8072d749108082d84c110613255632d10d582a01c1603828b6814b554848d143dc4a0dc50f0420b61304402ef000cb4cfc3a47a27040ef824b641cb5c10b51a45a59c5853c46524425083b0d4d2cd8d30a4c8008b48f0ef098c7c022f958cb60ccc8ba2fd68c9164cb89353098070480e0b2db062d65412b47100082d84c110008be5632d0b j))))) else (if g < 24 then (if g < 20 then (if g < 18 then (if g < 17 then (field 0x1774155d1219112c10020d700d0e0bf80baa09a707f40730055403c801c200af0000 0xe44e32a5c3305432c146f2e95be31000347982e5bb4878c580e13c41f38408de30c5a0e32a3da125b29e23a2c5b8d82fc305bce431a0117d346573266b246692665437045b0e64f0b2145cc550c64e2fea6250547072a3de570d65a7bcd75b8320042b7ba2e5ba4a7394263cde30c511383e1d21069e7d5a6125b20e5ae05781467842077c9e23292212197b8305bce479e045a4787786a6966c698187aa0117d3266a5d17f06664b265c557f26859951ee2818029863971f72b3849d31a172dd6f1866badc993350cb7c62001d465868b80a618ddc684ace10b2f6e70812888985cb75bc618022fa64cd668cac3edf753da188001b3cd1a2e0771a12cbdb172dda22266f1862889c103d91f3d8093d6162dc042d46c17a420f01b88a323493334a3534b3634c0c3d5182de723cf022d23c3bc008be9a32b993352e8bf7c33121f4290f185cb75bc61a64cd4176f228311d816221931d1917f1ac8a1cf042d4420f0162dc6c17a1f3d87c3317d3270eb4c0af1cfc39580cbc1208fc120e40b0c400108818f0810d1b52356b02c07029eb8b96e819698d9b5c40e3b78c11f874c08d98216a210780b16e360bd0045f42194419993e198be9938d50208241d81619800200fa1d0f91936544ad57f1ac162dc6c17a861be1b36b032d33f0e9172dd6f182008be83332843287c3317d327169c2911e1011a1f3a94ead93534b3634c2e8bf993356032f0a9c2911e1011a1f3a94ead908bc5042d4420f01b88a263d40d3d3032d3022d23f0e43c0db323493334a3534b3634c2e8bf993356032f7c3315632d189c1f0f1100ed293ab41ad403bc5092d94f11d3534b3634c032d33f0e40d3d3022d23c0db2e8bf833326032f923345632d14d582a01c1603828b6814b554848d143dc4a0dc50f0424b6410b5040ef9a45a59c5853c465083b00cb4cfc3901cb5d2442020b6130440022f968c9164cb958cb46b114913151bfd0cd09342d3b570158401403f8396ba48860416c2608a4d195c7999877a2819f2e1a22b1a00b37a76ae0971f59e20e9032909 j) else (field 0x11c10f430f090d1d0ba70a7d09b70739066105af0550048d0467042d024f00af0000 0x1ed011690d9c61e0700dc4506884a456b835f7859f71b117199169a90e9910e5150dcfccb8503a3a56f8b8020d003171c295c36929f6139f5be1989745f931f22c9975a1a2d799ed89a15619d0045f107da500ba4c7c807c045a4085a8065a60c6ac781b80a6cc841e27e1d2197d03d138207734325ca75b6644386a43a6c45d454360117cb265d066645d17f6868b626855867433210906900c9019698d9cdc4985c30df1f8748f44e08088cec8ba5d6c1543e83c03c2194419991745fb01978045f09ef01300e31000160fc347a44f0b42e5ba105b00e5aede30a98228922180117c4c7c91e6661fe90cc000b96eb78c2925f50c83b95c36931f20045f47999857b2085a80469a841da1f7d143342ed5c0337d26a444643e2603e1413df2921c1a21218210500be915ae160140d7ce5c70a140ea107cc320ee570dac065f64687586755066cb265cac65a0117c4c7c8410662422363033b310dd5ba550fa2d0005d17f54670f26600117c17d50f44e0dc451b114999141745f931f2599a25719e04fe2785c0a807263e4008be05fe4f0b8330004a2282e6ea975b00e0104c7c80117d1e66615ef931f2016e80f7c62d7c207732989384c039342d8596d941c12a09716435161f14b18a51112929e48396ba48868496ca788e8b16e360bf0c16f390c6949f00045f4919a499950c4116c39954308517313c2d950c3a9894139c0ce1035098e929e48396ba48868b16e360bf149f00c8023756e8b5f08045f4919a0aea2c3cb2d3ca092d94f11d182de7218d293e09233409 j)) else (if g < 19 then (field 0x1da61b2a19511761166413eb125d11480fa80d170c7a0b64085e0644037a01640000 0x268ce2343a074c220c3848408b4830e25704e0f037032228ccffcc87c4c07c2525fc74e2c9aff946b681c0246c5e4705e8945f5aeb70ba2fd68c9164cb898f92b0ceaa0cd8022fa3cccdf0cc5e4cc083e1b11a0302817106683e43c2f862727606830236c362f2382f44a2fa3a716603e0643e3292fed75b85d17f5c679586755066d1e666f8662f2660311e683f43a2f61c2426071f60680fe35eb8278631141a7fa663f32d3004f0b2382f44a2fad75b80e012a35b5586745d17e4c7c95c6780117d1e666f866233d0f1f40e121022d20c3895f2f35c1383c0dc0700951ada5a3245932e008be0de878fa0709081169061c4af979ae09c1e06e0644519916cb4c01910e5150d93c2ccfc929383aa8d6d04dfd928be8e0bd039b9b5d6e0adfa95c36be198c7999d619d5799e931f21745fac9972d192105ca9a2300f00e530e6165b64e2fea825d2a3df4444f424453a416697f26c7f45c70a3200434006d75b80e6e60117d6468629174bad82a87d07807281800b2db971f75412ea322ea22299e212008beb4345b33440eb4332281412ba192e53adb233620a80701bd9082d8042d40d3a76916b4c111420ed0fbf8383ac07373ae33c008be613256032f158b14c39ce103138bfd0910ca8f898c45199fb869e00608825d6c03c038596daa097511fb01969811b09f8748f44e171c28c8010d001839b98e0bd35d6e5699dd619d1745f931f22b1968045f419993e19890c5caa1f678840a06028c8b65c7e6bccf6b8cf022fb69a230cbe8138b43222123224a0a2733228383ac8d30d1e89cad33bae33c2e8bf0e9084670808080cd3c6ce6e2071e1cc2432fa07a2726e458404452eb601e01ca61cc28fd0d4888c88868289cd88a41c16286684a01fc2cdf5dab805c01466fcc64fc094fb09cfacb8e14ae1b610ca0ba2fd80cbc022fac8d0eb4ceeccd1098f909ed20180e042d4032d3053543c0dc0636a420f13f0e90cbe81e89c103b99f92551ada362293222135222a0a27a19a176ae0008be5932e833322e8bfb2343ad33bb33441bb448830444880cb4c30e6198be58c544fc3943e270d8848d4876766227e494aa1f546b682c03426fc8a01741cfc47c60820dd9bab745a000b8e14ae1b494fb09cfac64fc184c9580cbcba2feccd12c4d08022f898f920ccc892d1212a11201032d30c3986515a642f73f0e50f89c36229a192e3520853adb9b9870a807298732e385083761f1826eadd613256032f2e8bfb3344b1342008be833321b8330207311f89b9879690f0c108298732785848ad70a0091b1812e8bfa8336aa3385632d263e4008be7933012 j) else (field 0x17fa16581544142e1279105f0e6d0d1b0b7a0a16087406e60580040602b601ca0000 0x2c420823138542036c121131c815651591e0965f14b3288a172dd1f39b1c38d6f1811535d4bad803350af33d2e8bf263e47933015ee41ad4128450380e11112052d563150450f5671655d1405c13c008beac33aad33b0ee346e2286a20cc8500c04fccc51cc45197250cba2fc98f92b4ceea4cdeb8cf2a8ce03a592e3ea4f126491063c28a3671b0460a37114642806027e6628e6228cb9286bb25268715206525d17e4c7c95a6775266f5c679546702d6d85403aa0950516d08c1629090889ac86c0e07a0588076a0d6a01de2869e98416c0396b8196981169328ac2e09ba6088248841f8721e06d8045f30197ab991ab1968ddb41300ea4244165b621058a8252246b4bc282c629e0e5ae92210105b098220201da835a80778a065a67e1c81a7a6045a4781b60117cc065eac65aae6463373aa897854038740e0416c0396b811692f97926088248841e06d85e048720306a00852000045f2b19688dedfc6bc72050c6228785f0cce4e046d4c220cc10200901c6c5e4705e8945f5aeb72b0ce8ba2fc98f92a8ce23cccdf0cc5e4cc0566cce23876050ca2289c5fc745ecc8e3e547c1fc6b86c5e4705e9aeb7039018ba2fc98f92a0cd9f0cc5e4cc04b8e3188a2f8833314b3114a5e8e30e81a073863cae11b1791c17a2517d6badc0e4062e8bf263e4af33dab3398f3337c3317933015e40ca228c220cc84f0c04ed6e3743007ceeb48070146c5e4705e8945f5aeb70ba2fc98f92b0ceaa0cda3cccdf0cc5e4cc0528e278591d8142717f1d17b951eb7f1aa070205d2f00bc041b1791c17a2517d6badc263e48f3337c3317933012e44ca228c220cc84f0c04ed6e42922b5c1b00c6c5e4705e8945f5aeb70ba2fc98f92b0ceaa0cda3cccdf0cc5e4cc04e609e164ca2289c240c8248be20cc50083a0786c5e4705e8945f5aeb7098f90ba2fe3cccdf0cc5e4cc046449a164c6228a025ccc264705e8945f5aeb7098f90ba2fe3cccdf0cc4335b0d81d128370f1291412b53adb0a8070834f103be02bc0072d7042d4022d20c389691695e14249109420ec3c0dc0a400008be5a3245932e17 j))) else (if g < 22 then (if g < 21 then (field 0x17551603145012ec118710c010240efc0d1e0c1c0b1a096507da0610040b01510000 0x16f8c4003a9e70d17052117bb8cf93c2d0396b969f6248864b8fccc0fe8045f131f247999d799ed719e08f92d8bc1883c298a6240fc150f8372c18e1e46b178378b0130f7110f667166631542c06c3489c2d3fc44ad5b63e5b1342263e42e8bf16fa861c11f8223489c21184363a2881c93088329186251851f1826eaddb13422e8bfaa338993358f3338333212dc9944540cd6990d7bf47ca256a8240701a0e0316b2388140a0d8ec0b8e20cd799e9745f931f25619d0045f0941a3ead3170272084d1a2e07719b24370062d6471028141b0a8a321b1331b67f9b42e8bf263e4ad33bae33c088a331b9321af819c67e991878eb74adf2084d18800243702e8bf263e4af33dac33a008be0fdb872058860c47866c8c675dab80660005cd8c0a03814b551506018b591d05c64b7dd4f686d05810b507cf623075a046cd083c0022f9f4c9df0cc4636f1d816228311d0f9220fb7f1ac8a1cf1f3d8042d4420f01b4167c3317d3270ddb872058860c4784088c412046ce307587cf6010b51083c06d059f0cc5f4c9c3726e95be430623100046208346d28d5ac0b01c0a82a2e5ba065a6de3027e1d11439f183ac3e7b0085a8841e00117cf2660f8662fa64e2d488e0f08a0c466000803e8883ec64d9512b562873c10b51083c2186f4740605cb75bc604022f9e4cc1e8c99f0cc5f4c9c538c1b88a1a883331f9311f89690f3213c3013b278585b90a2510c2738848ad706c131640a0c40c2e8bf263e4ae33caa338ac33aa83368f33317924a8f613446124418e89d0d9c6c01818dc45198a5988a51909e1809daf49cadc90a8d6d04e091a1c50740f06206481949745f931f25799ed599cd619d5419b0d6de3b02c450623a1f2441f6895aa0901c085a83e7b11439efe358841e03711466822368206481e0c5ac8e1fcbc81c4a228066a0975b00f00e2c8142a6ba165b6a881a1d03c188180117cfa64ef86625d17e4c7c91e66647121082b63153121132f88365159313925f14b0335010111251144bad8a83362e8bfaf33d8f3336032f11 j) else (field 0x1da41c511aaf1847149d12d511fc0f450da40ca30adb099f070d0455022900b20000 0x84a2e83c3602a3c3bf1b1f847078895aa207b2080221a7801881806020388322c8140401e3285c0117c235e9344795c579a0f11c0f246c7e11c1e0e87c9015d581a03f8d78982407023980a99a8aa3147b2256adb1f2d619d589a15419b0ad414c39084221a457970cc0a87c1c16052119b58bb19c47960cb938ca8987bd81a05010e4a8f8b38b298e16982139001f851da0e81f3a56fa256a8720a069e00100786206018085619d0045f0ff08551545183e5916a6e2ee242e86c76f6a68ecc2be611064a8404e11a682ecd51f02908822858280742685760682d42e47085065114895aa207b208022388322c8142e008e95be366c814768426ce3e6cc466d06084e1c8281a7800401e18818060204007e3a07d566725d17f5e67a4c7c80117c5f5c6a2a857854c51ec895aa7085014768e95be1c82826856d42e4651141a7801881806020388322c8140401f626855e67a0117c4c7c85d17e2f64668f71383944ad5103d9040110d3c00c40c030100200f008be0bcc51138491060f05c6c6906268e24733692aa6d146548526a160c51ec26090895aa207b208022366c83e6cc6084e4007e3a07c65114388322c8147085014768e95be1c8281a7800401e18818060205d17e0117c4c7c8475f3088365952254201182e27076083971640a103d9040110d3c00c40c030100200f170041b364628f644ad5ab3392e8bf008be15aa3147b1a45888422160cb8a87c0987bd010f358bc338b3a256ad89a15b1f286d915c39094221bc5d170cc0a87c1b95fd2119b58bb19c4719213150cb138ca8887b5819f4e103ca8f8318a9a256aba56f851da120205419b0bde9bc578a4221b452960cb8987b9a95f5010e338b28887b318a9a256a950cb4e103d619d5419b0857c69138631145278c5a1026c58c6658b473445b1726e3c6683c42a5776a68d6067c5f848703c91b33ced5c04707833000207b2080221a78018818060203e844388322c8140401e5d17e4c7c96c7ca0117c43ecc62a8210886915e145b45857aa42484d11e683c4261ee2a579606812a3e2ce2ca6311466846895aa388321c8281a7800401e1881806020703c91b33c47078ed5c0330002c81562685586745d17e4c7c96c7ca0117c4706625924a8406b83e4e11a527b6683c45a343606834445064116207b2080223e8441c8281a7800401e18818060211b33c47078ed5c0330002c8145d17e4c7c95c6780117c39448a0c8820907106466000883ec803e860b7864d9a28742186f9c86280803c0c0401004512b54022fa10ca20ccc84fa8218302b8692318c2d1902918e71ade263e49933509 j)) else (if g < 23 then (field 0x1a09197f177915d8142512980fce0f340d6c0a9d09ed07ad06fa0507035200990000 0x16900dec1e0700c16f390c53e198c199903ee2430643f048381c0361be775a40301c423384633a0c6d4ed5c11038f183b0065a67e1d2085a8841e22e5bade304305bce4314f8662f26600117d0666508650359d76ae02283219800220fb172dd193668c1d88a1d06f1821ec3c2943d1c4191843644ad5040110200f1640a008be843288333215fa5c0f031000500c04d7d8345c0165b6497baee342a825c567082e5ba105b0597b74444cde30c9822a2c8140117c4c7c9346573266a2dd122833898fb21c3b8d1de3589c44ad5103d9040110d3c00c40c030101c419184361640a0200f35438b43452e8bf008be14885b094847806c21a363f0bf0c08e0f0750c6086e4cb0e48c0d0650b8450d0710645902839050b4ff0610d8500e84d0ada85cc810ea24738d6270d50e040f641004434f000803d12b540c04031030ba2febccf4022fad0d149251741e211bf301c01b1bd858faa83367a32608bc371c22e126858fa51ada1f83c09844240fc150f81d0f9342c0a42358e1e46b1787f1af378b63188a44ad5b5348b63e5ac33a2e8bf263e41784a2e83c36609038603a1f26057cfe35e631146686e460683285c28074441f6401f4261ee5a7f9143a70c382ce2cc521406c144895aa207b2080221a7801881806020388323086c2c8140401f586745d17e4c7c9626840117c49f8470791c3c83a8626f16b04372895ab6c7cb5e67a136e590d245060651145831e441f66475f4043b143a6691386c86a5231c3e31438312e35bc895aa207b2080221a78018818060200401e4c7c85d17f626853266b06664f86620117c3b086888a630768706247c629c6b7accd120ccc9f0cc42610d1114c60ed1ac4e148c70f8c50e0c4b8d6f0be199a8aa3147b2256a881ec82008869e0062060180801007d99a21745fcc99ac19993e198d89a10045f0cf7632744ca2288a0ccc87487c742263ec870c871064590281004512b5434f000803c310300c042bccf4ba2fc98f92b0cea10ca0022f85b9a611071137e4a8404104a2e83c3e37c3637a4e5730b1f43f8603a86304372651146485e3285c207b2080221a7801881806020602a6c51ec895aa388322c8140401f566725d17f08650f464d5e67a4c7c80117d5066c4771e1ad1b1ab7e8f90200f44ad57a326008be08 j) else (field 0x10810f1c0ece0e6d0e220dac0c840bd20b1209fb099a080c064204df0329028d0000 0x1110f89c4bad8351c107861859832b188291862a39a6eadd250899e211363a36032f2e8bfb134299335aa33812b4806f00f037164cb812329d5b21981211814b265c0b307866c84671dab8013fc2943d182de092d9721904f12006dc3bad20c83a0180e133600543e14c49092d9042d40b2e74f11c420ef551305932e008be0fff060b7824b65c86413c480a4286888a6ccd10ba2fc27808b48150f8f037824b6410b503a1553c471083bc022f82a2146cca11e221ac551ba23970cc0907f9088195a2352221a356b328adc40e4d519c074148f1163878ed4d1d1ab581784288652c87c2a196082d81a2e00b2db172dd9c2054c117771a05412d282c76f1889e2119f2152e198a4443ab339aa33814ed46612c2a14c8c410504023076da45bcde2ec54404d0b29ac5ded4d1c8440e207243c3f978518483fd9456c784091ab5a046d6d8f96a8ce05fd140cf968d0859dabb5700cc259188215856d1114c60ed4b8fc10881c40e48f0812356b408dad99a25519c09590651286b154564625045e6e46868467303f93e42b6067f6a68e42207103921e1fcbc28c241feca2b63c2048d5ad0236b54671566722d726e3c6683c42a5876a68f6067e703c96c7ca1191d84e1c83d062d61a8242419447104213728e1e1228321c440221932019274adf188001a43f182de172dd042d4032d38d30d8c1d88a1d0861be7218a6f182420f13f0e91640a0543e008be843288333221 j)))) else (if g < 28 then (if g < 26 then (if g < 25 then (field 0x14d912e7110910920e7a0df20d530b9d0b2609ea0796060b055b0431028f018d0000 0x1b91141910412110c9900c93a56f8c4000d21f82a110c16f0b96e8216a450e8430df390c5378c1210788d8438e22c8b227060420045f42194419991745f8cf482f0d00706c5823e26236282389d5b2118bd40438ce2ca631145a8946676ed22dc528a4388b22c89c208b61a89e181084c7c9586745d17f66688310d45f15810048171745ce88022f81bb84a0d506b505112c0e039785184116da45b9a85cc482b19c59409171fc6bcc6228ccedc71164591383513c30210150f8022fab0ce8ba2fc98f92d0d16ccd12a8ce06f8473154eeb48711645913830210ba2fc1e2781969866299f872860420d843b01979745f8472a0f0542d042221cc401d4241ce421d67d5a6058b10c382c62a82013a3610eca2b710392388b22c89c181083e883626845d17f546702d06460b7808b49c8624f0381f0cc41bbda45b44e0d4ca2284c3b8c8eb506b500f15c402759c5983513c30212b8cf0ba2fc98f92c4d0842dcb21a48a0c0ca228b063c8862cc8ebdc6b785f1585c088811448440d1ab58160386c21e20724a5148150f87d1062874e8087409154751503513c3021098f90ba2fc022fac4d0aa8ce07bd170d1158d0140cf859dabb5700cc00169fe4b8fc4f10894a290b22706042522218c96fbaa24128448045f1745fd519c0a710ec099dd690d843c08da8b227060421745fd519c04da40383a781c20875a467603075efe35e63114667283610e2c89c18109586745d17e4c7c81fc386c0d0e4098786f0f0710e070039a69dd6900dec8496c8216a2788d21076af0a3408da8b227060423e198b01979745fd519c0afba305bc125b2105b0e431c9e23c9822a4a1122c89c181084c7c93266a5d17e1b152889c4bad8351c10782a858ea120e7100e5113963ead30282517450363a30c0846515b993352e8bfb13426032faa33814 j) else (field 0x167e142d13cf13a8120610c80f020e510ceb0ca10b5308eb06d405be03b8022e0000 0x361c2141e2160469c915ae0d00e128de145b4165b6ce2c6a4244bc288a82542114a23156540c81a89eb8276c62a6c82aeca2b8cc2c0d22dc0117c628c5666896868b5266f5066c068cc3db0988d8a08e021a92756c82c6c110a902e90221a40e0c0b063c8862e8087228748c62288c630ccec9c6b783513c711645913a30768b512898f92b0ce8ba2feccd100d19857a5128442b8680a00c0e0f5150f808c3e44ad504c6b5c13b2d44a6b177b5346263e4008bea833610bc8c3cc883c906b500e038191a808e3a28748c6228cd1a471165fc6ba3076a3878e908d2d4d18022f80d19ab0ce8ba2fc98f92ccd12a0cd85e002716c46208705988d5acd22dd183b45a8956668813610543d02e26970d1140cf920cf3b5700cc000ca341185c111d9cb8fcc08db440e516a250045f5719e599a2097a483283a322e95be091108c2100c1c40e5430e01ac4e17c41948c30d8c0b756e81a33599a25419b1745f98a314c99abc99808d394c3097c4188415158c4128c2841cab756e8b410902329087589073cf109440e5328ae1ac4e14a321aa318f8748d87408072860721f5699745f98a3147999d99a2419993c99830197ab1968fe7248830782a298a4371c2301c011396858ea0c0e41b0e8b5348120e76515c3589c2946435463100e51f0e93ead32e8bf31462a8336b3344833326032f793305632d1bf7460b7824b6420b6094e71c86393c479304545913830390fab4c98f9264cd558cb43a9a208211182a172dd082d86f1854c11424883200ea110e63039d861c1631540c0e4100e51b0e81f0e93ead38f3332e8bf31462b134283332793306032f5632d1aa82002c44398231698c550d22704839c7c3a4d8e84fab4c0b1844116ca51499456c30210022fac4d08ba2fe0cccaa8ce053a417868038362d44c1411ca22286916d3288a2c11f1311b323ae4ead908c5aa021d671663489c1f4603645f0d44f294521c4591644e0c0841045b263e4ae33c2e8bfb13421c j)) else (if g < 27 then (field 0xfc50dc20d750caf0c280ad60a74099c0824074c0686046c03c7035501a1008a0000 0x1582a1e8161303a254b8688a067c906787866cd0b2ddab8066000651a2908d638790de2d4880cc711645c0886d1ee046da5c7e4c5188022fad8f96b8cf00d1986a3e570d09d5b24c7c809d201c1804434918c6110c5960c7b8d6f0e22c94a3b931f205692c18f0937771ade17c7c29477263e407b7c62001d4f3868b82908c5dc680aa188a91d4a51de7883a7cc6c20b6130450022f898f923ccce40ca446dd168236f1810346679330058a33228323b1a1c4c0d44f1c4591644e2e8bf263e4ae33c034660bb4232243822a33228143a6a1c4c2c8682c478182de08c418d30d7218a3609f1ec762e8bf83332263e4ae33cb63e513ae222183821e3221c9f91f132a98b30c4ead908c41b63e5ac33a0bf6cb513060b7824b6688899c86393c47898f9268cae64cd42adf18800753ce1a2e0a4231771a02a8622a475082d8170224c1141b08524c74304731846d2d44a9f2169e2123589c1644e008be263e4034668f3332e8bfb4345b33441bd1e88c96fd21183a8cb4e101ce98c8045f4819484c6351062e8ce068cc5d17e628c40d566e8d65622e242260a87c975b0120160f8e42e0444a1103610c2c89c1a89eca2b93c424308da6b138628c40117c068cc5d17f666882d1c0dd1b8ad1c4611b678848d6270591383513c5d19e7081eccd10ba2fea0cd80d1983adf18800751961a2e029865771a0008be07 j) else (field 0x1049102a100d0ff90f0b0d6a0ca50bcc0a6608c406d305e60481014e010000c60000 0x1c022f80a0117c0517c05cf97c419a633928c28d8143756e8fa44906440b2271745f98a3147999867121a720d22707e098d87286c7161e671dab80660006522ca51dc7d224832205913a1922ac8d0cba2fc0d19accd11e8c98022f857c11b8d112614fe3563504c403240a6cee95bef464c068cc15ce3589c889bf351c1294771f48920c881644eb43452e8bfb13420bb7c62001d464c68b80860c9dc67060b7810b505c0a48cdca287422071dc8629083c471164022fa10ca20ccc84a24a1c4c228322c868182de042d4223712c47808c418d30d7218a420f13509e1ec871fc841c459294771644e263e4833322e8bf15ebc5e3f0ec0a8116916a3d5010ec50e98e9b6411821e06f9a44e0d4129b2368b96e8be42b78c1c32430e22c94a3b8b2270fe42589a13c9981745f81a330ce15bab749220c5a094c07006c6f63ccccba2fcc51880d19aa0cd9e8c9833363b02a045a4ed5c03a6d902364781be330003504a325be2e5baea324de306388b2f464cf26600117c068cc2520c4f200100bc892088d204150f8251fc611fa30765a85c9a45b57851cca228c8ed8ace8048e79fc6b8be20c951f45c0886d1ecb51ea808762c7562874c7c278d8288d31e43513c71164a51dc5913ab8cf2bccf4ba2fc98f92a0cd8c51880d19ac4d0ac8d0ca6e44810705c4b0346604b890c3d00e0cc0ee87619918800218341a2e0042d47719d420f31c459008be0a j))) else (if g < 30 then (if g < 29 then (field 0x2550230020b01e601c1019c01770153012f010b00e700c3009f0067004400220000 0x1626132502ad309928154584c940a3d3266a051a6032f0288b01978176b0197816fbc998016dab196814f9745f814f1745f814e1745f8145131f21745f81e8263e402b40d1980a60346602 j) else (field 0x4470322020b01e401be01980172014d0128010300de00b90094006f004a00250000 0x5408b4878db4f12646b244741088010c63238692bc87230711647d22483220591385d2343e4a9aa539b252c564143cce11828bb5700e22c94a3b8fa44906440b22710e460ba468744f03466028aad8f940a28ae33c02876c4d080bb76c7ca05dab334402ecd719e01756c8d0c0ba76268405cab334402c541999015baccd100ad6c264a0566b134202 j)) else (if g < 31 then (field 0x945091f08f908d308ac0885085e0837081007e907c2065e046e03930255013f0000 0x16ca7a5c815b098970056a2125b814a20fcb6029401f96c0527c3f2d80a4f07e5b0149c0fcb6029361f96c052683f2d80ad08c890e12b4cd2b050e9a87130b324c60b78b11e234c35c9290d925cd52587b2d4a52753ab64230302f2c44accde2d84a0d8c72508c63050470cceca312a5a528cd7254d52d071164b41bcb01b9c6b785923c5f2cc10d4434f4c08b48f1260a52753ab64230302f2c466551bc5845e3f110c58988d991d7d0255c525333a508b247b8d6f05f4c2706c598fe2623740956ce9426992a6c964086a21a7a6045a4789305293a9d5b2118181796221d28941b15e498a08e16a2534a51821a8869e9811691e24c14a4ea756c8460605e58874a832c948bc7e323af2d47aa04ab8a4a634c953646d17cb01f48920c88294771c4590d4ae1644e10 j) else (field 0x444040a03a7036e034802e502ac0272020000ea00b0004e00270000 0xb694932c273300e480425f84a6003a6205a6502c898d2e8433240edb544c802924189821097e1f96c2498e0b2b694bd13cc603d7c3f2d84f3180f8094c00d4c20fcb6044be134c506b6c2b241504a828b68472494848c44d781d31025300212fd952ec3f2d8313059d2f03b4d0fcb601cc303f64253003f2d8112f8353081657062608140c094c002 j))))))

private def C : Certificate where
  nroot := 721
  bank i := let d := packedClauses i; clauseFrom 9 (d%256) (d >>> 8)
  fromVar := fromVar
  toVar := toVar
  rule i := unpackRule (rules i)
  hints i := let d := steps i; hintFrom 11 9 (d%256) (d >>> 8)

private theorem check0 : Checked (C.check 3) 0 32 := by_table _ _ _ (by rfl)

private theorem check32 : Checked (C.check 3) 32 64 := by_table _ _ _ (by rfl)

private theorem check64 : Checked (C.check 3) 64 96 := by_table _ _ _ (by rfl)

private theorem check96 : Checked (C.check 3) 96 128 := by_table _ _ _ (by rfl)

private theorem check128 : Checked (C.check 3) 128 160 := by_table _ _ _ (by rfl)

private theorem check160 : Checked (C.check 3) 160 192 := by_table _ _ _ (by rfl)

private theorem check192 : Checked (C.check 3) 192 224 := by_table _ _ _ (by rfl)

private theorem check224 : Checked (C.check 3) 224 256 := by_table _ _ _ (by rfl)

private theorem check256 : Checked (C.check 3) 256 288 := by_table _ _ _ (by rfl)

private theorem check288 : Checked (C.check 3) 288 320 := by_table _ _ _ (by rfl)

private theorem check320 : Checked (C.check 3) 320 352 := by_table _ _ _ (by rfl)

private theorem check352 : Checked (C.check 3) 352 384 := by_table _ _ _ (by rfl)

private theorem check384 : Checked (C.check 3) 384 416 := by_table _ _ _ (by rfl)

private theorem check416 : Checked (C.check 3) 416 448 := by_table _ _ _ (by rfl)

private theorem check448 : Checked (C.check 3) 448 480 := by_table _ _ _ (by rfl)

private theorem check480 : Checked (C.check 3) 480 512 := by_table _ _ _ (by rfl)

private theorem check512 : Checked (C.check 3) 512 544 := by_table _ _ _ (by rfl)

private theorem check544 : Checked (C.check 3) 544 576 := by_table _ _ _ (by rfl)

private theorem check576 : Checked (C.check 3) 576 608 := by_table _ _ _ (by rfl)

private theorem check608 : Checked (C.check 3) 608 640 := by_table _ _ _ (by rfl)

private theorem check640 : Checked (C.check 3) 640 672 := by_table _ _ _ (by rfl)

private theorem check672 : Checked (C.check 3) 672 704 := by_table _ _ _ (by rfl)

private theorem check704 : Checked (C.check 3) 704 736 := by_table _ _ _ (by rfl)

private theorem check736 : Checked (C.check 3) 736 768 := by_table _ _ _ (by rfl)

private theorem check768 : Checked (C.check 3) 768 800 := by_table _ _ _ (by rfl)

private theorem check800 : Checked (C.check 3) 800 832 := by_table _ _ _ (by rfl)

private theorem check832 : Checked (C.check 3) 832 864 := by_table _ _ _ (by rfl)

private theorem check864 : Checked (C.check 3) 864 896 := by_table _ _ _ (by rfl)

private theorem check896 : Checked (C.check 3) 896 928 := by_table _ _ _ (by rfl)

private theorem check928 : Checked (C.check 3) 928 960 := by_table _ _ _ (by rfl)

private theorem check960 : Checked (C.check 3) 960 992 := by_table _ _ _ (by rfl)

private theorem check992 : Checked (C.check 3) 992 1024 := by_table _ _ _ (by rfl)

private theorem check1024 : Checked (C.check 3) 1024 1056 := by_table _ _ _ (by rfl)

private theorem check1056 : Checked (C.check 3) 1056 1088 := by_table _ _ _ (by rfl)

private theorem check1088 : Checked (C.check 3) 1088 1120 := by_table _ _ _ (by rfl)

private theorem check1120 : Checked (C.check 3) 1120 1152 := by_table _ _ _ (by rfl)

private theorem check1152 : Checked (C.check 3) 1152 1184 := by_table _ _ _ (by rfl)

private theorem check1184 : Checked (C.check 3) 1184 1216 := by_table _ _ _ (by rfl)

private theorem check1216 : Checked (C.check 3) 1216 1230 := by_table _ _ _ (by rfl)

private theorem bound0x64 : Checked (C.check 3) 0 64 := by_halves check0 check32

private theorem bound64x128 : Checked (C.check 3) 64 128 := by_halves check64 check96

private theorem bound128x192 : Checked (C.check 3) 128 192 := by_halves check128 check160

private theorem bound192x256 : Checked (C.check 3) 192 256 := by_halves check192 check224

private theorem bound256x320 : Checked (C.check 3) 256 320 := by_halves check256 check288

private theorem bound320x384 : Checked (C.check 3) 320 384 := by_halves check320 check352

private theorem bound384x448 : Checked (C.check 3) 384 448 := by_halves check384 check416

private theorem bound448x512 : Checked (C.check 3) 448 512 := by_halves check448 check480

private theorem bound512x576 : Checked (C.check 3) 512 576 := by_halves check512 check544

private theorem bound576x640 : Checked (C.check 3) 576 640 := by_halves check576 check608

private theorem bound640x704 : Checked (C.check 3) 640 704 := by_halves check640 check672

private theorem bound704x768 : Checked (C.check 3) 704 768 := by_halves check704 check736

private theorem bound768x832 : Checked (C.check 3) 768 832 := by_halves check768 check800

private theorem bound832x896 : Checked (C.check 3) 832 896 := by_halves check832 check864

private theorem bound896x960 : Checked (C.check 3) 896 960 := by_halves check896 check928

private theorem bound960x1024 : Checked (C.check 3) 960 1024 := by_halves check960 check992

private theorem bound1024x1088 : Checked (C.check 3) 1024 1088 := by_halves check1024 check1056

private theorem bound1088x1152 : Checked (C.check 3) 1088 1152 := by_halves check1088 check1120

private theorem bound1152x1216 : Checked (C.check 3) 1152 1216 := by_halves check1152 check1184

private theorem bound0x128 : Checked (C.check 3) 0 128 := by_halves bound0x64 bound64x128

private theorem bound128x256 : Checked (C.check 3) 128 256 := by_halves bound128x192 bound192x256

private theorem bound256x384 : Checked (C.check 3) 256 384 := by_halves bound256x320 bound320x384

private theorem bound384x512 : Checked (C.check 3) 384 512 := by_halves bound384x448 bound448x512

private theorem bound512x640 : Checked (C.check 3) 512 640 := by_halves bound512x576 bound576x640

private theorem bound640x768 : Checked (C.check 3) 640 768 := by_halves bound640x704 bound704x768

private theorem bound768x896 : Checked (C.check 3) 768 896 := by_halves bound768x832 bound832x896

private theorem bound896x1024 : Checked (C.check 3) 896 1024 := by_halves bound896x960 bound960x1024

private theorem bound1024x1152 : Checked (C.check 3) 1024 1152 := by_halves bound1024x1088 bound1088x1152

private theorem bound1152x1230 : Checked (C.check 3) 1152 1230 := by_halves bound1152x1216 check1216

private theorem bound0x256 : Checked (C.check 3) 0 256 := by_halves bound0x128 bound128x256

private theorem bound256x512 : Checked (C.check 3) 256 512 := by_halves bound256x384 bound384x512

private theorem bound512x768 : Checked (C.check 3) 512 768 := by_halves bound512x640 bound640x768

private theorem bound768x1024 : Checked (C.check 3) 768 1024 := by_halves bound768x896 bound896x1024

private theorem bound1024x1230 : Checked (C.check 3) 1024 1230 := by_halves bound1024x1152 bound1152x1230

private theorem bound0x512 : Checked (C.check 3) 0 512 := by_halves bound0x256 bound256x512

private theorem bound512x1024 : Checked (C.check 3) 512 1024 := by_halves bound512x768 bound768x1024

private theorem bound0x1024 : Checked (C.check 3) 0 1024 := by_halves bound0x512 bound512x1024

private theorem bound0x1230 : Checked (C.check 3) 0 1230 := by_halves bound0x1024 bound1024x1230

theorem impossible {F : Family} (B : Bad F cX (cY 3)) (ep4 : 3=4 → cP ∈ F) (ep : 3=5 → cP ∈ F ∧ cQ ∈ F) : False :=
  rule_out 3 C 1229 bound0x1230 (by rfl) B ep4 ep

end KWCase3
open FiveAbstract

theorem solution (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (u : Finset (Fin 10)) (hu : u ∈ F) (v : Finset (Fin 10)) (hv : v ∈ F) :
    ∃ w : ℕ → Finset (Fin 10), w 0 = u ∧ w 5 = v ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by
  change Walk F u 5 v
  classical
  by_contra hn
  let M : System F := ⟨hcard,hridge,hlinks⟩
  obtain ⟨h,G,B⟩ := canonical (show Bad F u v from ⟨M,hu,hv,hn⟩)
  fin_cases h
  · apply B.far
    have same : cX = cY 0 := by decide
    exact ⟨fun _ => cX,rfl,same,fun _ _ => B.left,by simp⟩
  · exact KWCase1.impossible B (by omega) (by omega)
  · exact KWCase2.impossible B (by omega) (by omega)
  · exact KWCase3.impossible B (by omega) (by omega)
  · obtain ⟨G',B',hp⟩ := fourth_shoulder B
    have ex : cX = ({0,1,2,3,4} : Face) := by decide
    have ey : cY 4 = ({4,5,6,7,8} : Face) := by decide
    have ep : cP = ({1,2,3,4,5} : Face) := by decide
    apply B'.far
    rw [ex,ey]
    exact KleeWalkup67.FiveStep.four_label_exchange G' B'.system.card B'.system.partner B'.system.links
      (ex ▸ B'.left) (ey ▸ B'.right) (ep ▸ hp)
  · obtain ⟨G',B',hp,hq⟩ := shoulders B
    have ex : cX = ({0,1,2,3,4} : Face) := by decide
    have ey : cY 5 = ({5,6,7,8,9} : Face) := by decide
    have ep : cP = ({1,2,3,4,5} : Face) := by decide
    have eq : cQ = ({1,5,7,8,9} : Face) := by decide
    apply B'.far
    rw [ex,ey]
    exact KleeWalkup67.FiveStep.disjoint_label_exchange G' B'.system.card B'.system.partner B'.system.links
      (ex ▸ B'.left) (ey ▸ B'.right) (ep ▸ hp) (eq ▸ hq)
