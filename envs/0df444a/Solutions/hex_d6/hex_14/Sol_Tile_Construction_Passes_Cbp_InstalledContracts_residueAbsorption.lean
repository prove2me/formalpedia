-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:56:16.170433+00:00
-- url     : https://prove2.me/submissions/36ad1221-0f67-4d8b-9595-e19b556e2557

import Theorems.hex_bf.hex_cd.Thm_Tile_Construction_Passes_Cbp_InstalledClosure_parityTable_taken
import Theorems.hex_c8.hex_99.Thm_Tile_Construction_Passes_Cbp_InstalledClosure_parityTable_untaken
import Theorems.hex_55.hex_3d.Thm_Tile_Construction_Passes_Cbp_ClosureCheck_residuePostAbsorbed
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

theorem scanO_append (q : σ) (l1 l2 : List Sym) :
    scanO f q (l1 ++ l2) =
      (scanO f q l1).bind fun a => (scanO f a.2 l2).map fun b => (a.1 ++ b.1, b.2) := by
  induction l1 generalizing q with
  | nil =>
      simp only [List.nil_append, scanO, Option.bind_some, List.nil_append]
      cases scanO f q l2 <;> rfl
  | cons s l ih =>
      simp only [List.cons_append, scanO]
      cases f q s with
      | none => rfl
      | some r =>
          simp only [Option.bind_some, ih]
          cases scanO f r.2 l with
          | none => rfl
          | some t =>
              simp only [Option.map_some, Option.bind_some]
              cases scanO f t.2 l2 <;> rfl

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

theorem selStepCheck_sound {ct : SelCode} (h : D.selStepCheckB ct = true) {p : Ph}
    {g : Bool × Bool × Bool × Bool} {c : ℕ} (hc : lookupCode ct (p, g) = some c) {s : Sym}
    (hs : s ∈ selAlphabetF) (hp : phStep p s ≠ phBad) (a : Act) {s' : Sym} {q' : SState}
    (hstep : selectStep (fun _ => a) (canon g) s = some (s', q')) :
    ∃ c', lookupCode ct (phStep p s, sig q') = some c' ∧
      D.tableScan c ((encF s).map fun b => (b, isTake a)) = (c', encF s') := by
  have h1 := List.all_eq_true.mp h _ (mem_of_lookupCode hc)
  unfold selRowB at h1
  have h2 := List.all_eq_true.mp h1 s hs
  have h3 := List.all_eq_true.mp h2 a (by cases a <;> simp)
  simp only [hp, decide_false, Bool.false_or, hstep] at h3
  cases hq : lookupCode ct (phStep p s, sig q') with
  | none => rw [hq] at h3; simp at h3
  | some c' =>
      rw [hq] at h3
      exact ⟨c', rfl, by simpa using h3⟩

variable {D}

/-- **The table scans a word as `selectStep` does**, from any code. -/
theorem table_bodyF {ct : SelCode} (h : D.selStepCheckB ct = true) (acts : ℕ → Act) :
    ∀ (w : List Sym) (p : Ph) (q : SState) (c : ℕ) (out : List Sym) (qf : SState),
      (∀ s ∈ w, s ∈ selAlphabetF) → PhRun p w → lookupCode ct (p, sig q) = some c →
      scanO (selectStep acts) q w = some (out, qf) →
      ∃ cf, lookupCode ct (w.foldl phStep p, sig qf) = some cf ∧
        D.tableScan c (actBitsF acts q w) = (cf, out.flatMap encF) := by
  intro w
  induction w with
  | nil =>
      intro p q c out qf _ _ hc hscan
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at hscan
      obtain ⟨rfl, rfl⟩ := hscan
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro p q c out qf hw hph hc hscan
      cases hs : selectStep acts q s with
      | none => simp [scanO, hs] at hscan
      | some r =>
          obtain ⟨s', q1⟩ := r
          cases hrest : scanO (selectStep acts) q1 w with
          | none => simp [scanO, hs, hrest] at hscan
          | some t =>
              obtain ⟨o, qf'⟩ := t
              simp only [scanO, hs, hrest, Option.bind_some, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hscan
              obtain ⟨rfl, rfl⟩ := hscan
              have hsig := sig_step acts q s
              rw [hs] at hsig
              obtain ⟨r', hr', hr'eq⟩ := Option.map_eq_some_iff.mp hsig.symm
              obtain ⟨s'', q''⟩ := r'
              simp only [Prod.mk.injEq] at hr'eq
              obtain ⟨rfl, hq''⟩ := hr'eq
              obtain ⟨c1, hc1, hscan1⟩ :=
                selStepCheck_sound D h hc (hw s (by simp)) hph.1 (acts q.ord) hr'
              rw [hq''] at hc1
              obtain ⟨cf, hcf, hscanf⟩ := ih (phStep p s) q1 c1 o qf'
                (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hph.2 hc1 hrest
              refine ⟨cf, by simpa using hcf, ?_⟩
              simp only [actBitsF, hs]
              rw [D.tableScan_append, hscan1]
              simp only [hscanf, List.flatMap_cons]

/-- `actBitsF` of a concatenation, once the first part has been scanned. -/
theorem actBitsF_append (acts : ℕ → Act) :
    ∀ (body : List Sym) (q : SState) (outb : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (outb, qf) → ∀ l : List Sym,
        actBitsF acts q (body ++ l) = actBitsF acts q body ++ actBitsF acts qf l := by
  intro body
  induction body with
  | nil =>
      intro q outb qf h l
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [actBitsF]
  | cons s body ih =>
      intro q outb qf h l
      cases hs : selectStep acts q s with
      | none => simp [scanO, hs] at h
      | some r =>
          cases hr : scanO (selectStep acts) r.2 body with
          | none => simp [scanO, hs, hr] at h
          | some t =>
              simp only [scanO, hs, hr, Option.bind_some, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              simp only [List.cons_append, actBitsF, hs, List.append_assoc]
              rw [ih r.2 t.1 t.2 hr l]

/-- **The table computes a SELECT pass from any code**: from the table state
coding `(p, sig q)`, on a word the grammar accepts from `p` into its final
phase and whose symbols are in the alphabet, followed by `E`, when
`selectStep` succeeds with output `out` and final state `qf`: the table writes
the encoding of `out`; its reset key is `kAlign` if `qf` has taken something,
and not live otherwise. -/
theorem selFromCode {ct : SelCode} {kAlign : ℕ} (h1 : D.selStepCheckB ct = true)
    (h2 : D.selEndCheckB ct kAlign = true) (acts : ℕ → Act) (p : Ph) (q : SState) (c : ℕ)
    (hc : lookupCode ct (p, sig q) = some c) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (out : List Sym) (qf : SState)
    (hsel : scanO (selectStep acts) q (body ++ [Sym.E]) = some (out, qf)) :
    (D.tableScan c (actBitsF acts q (body ++ [Sym.E]))).2 = out.flatMap encF ∧
      (qf.taken.isSome = true →
        D.keyOf (tableRun D c (actBitsF acts q (body ++ [Sym.E]))) = kAlign) ∧
      (qf.taken.isSome = false →
        D.keyOf (tableRun D c (actBitsF acts q (body ++ [Sym.E]))) ∉ D.liveKeys) := by
  rw [scanO_append] at hsel
  cases hbody : scanO (selectStep acts) q body with
  | none => simp [hbody] at hsel
  | some rb =>
      obtain ⟨outb, qb⟩ := rb
      rw [hbody] at hsel
      have hE : scanO (selectStep acts) qb [Sym.E] = some ([Sym.E], qb) := rfl
      simp only [Option.bind_some, hE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨cf, hcf, hscan⟩ := table_bodyF h1 acts body p q c outb qb hb hph hc hbody
      rw [hfin] at hcf
      have hbits : actBitsF acts q (body ++ [Sym.E]) =
          actBitsF acts q body ++ (encF Sym.E).map fun b => (b, isTake (acts qb.ord)) := by
        rw [actBitsF_append acts body q outb qb hbody]
        simp [actBitsF, selectStep]
      have hend := List.all_eq_true.mp h2 _ (mem_of_lookupCode hcf)
      have hend' := List.all_eq_true.mp hend (isTake (acts qb.ord))
          (by cases isTake (acts qb.ord) <;> simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hend'
      obtain ⟨hEw, hEk⟩ := hend'
      rw [← D.tableScan_fst, hbits, D.tableScan_append, hscan]
      dsimp only
      refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
      · simp only [hEw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · split at hEk
        · simpa using hEk
        · rename_i hne
          exact absurd ⟨by simp, by simpa [sig] using ht⟩ hne
      · split at hEk
        · rename_i hcond
          exact absurd hcond.2 (by simp [sig, ht])
        · simpa using hEk

end Data

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

/-- The header step of the SELECT start state (the table-generic form of
`Tile.Construction.Select.PhysicalCarriedWord.BF.sel_header`). -/
theorem selHeaderRun (l : List (Bool × Bool)) :
    ∃ c0, lookupCode T.selCode (ph0, sig Data.q0) = some c0 ∧
      T.base.data.tableScan T.selStart ((true, false) :: l) =
        ((T.base.data.tableScan c0 l).1, true :: (T.base.data.tableScan c0 l).2) ∧
      Data.tableRun T.base.data T.selStart ((true, false) :: l) =
        Data.tableRun T.base.data c0 l := by
  have h3 := T.sel_header
  unfold Data.selHeaderCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  refine ⟨_, hc0, ?_, rfl⟩
  simp only [Data.tableScan, hwrite]

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stateName_text_ne_q (n : Nat) (s : String) (hs : s.toList.head? = some 'H') :
    StateName.text (.q n) ≠ s := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [StateName.text, String.toList_append, hs] at this

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The numbers of `decimalOrderFrom` from a positive number are positive. -/
theorem decimalOrderFrom_pos (N : ℕ) : ∀ (fuel n : ℕ), 1 ≤ n → ∀ m ∈ decimalOrderFrom N fuel n, 1 ≤
    m
  | 0, _, _, m, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, hn, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hn
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hm
        exact decimalOrderFrom_pos N fuel (10 * n + d) (by omega) m hd
    · simp at hm

theorem usedQOrder_pos (m : ℕ) (hm : m ∈ usedQOrder) : 1 ≤ m := by
  simp only [usedQOrder, decimalOrder, List.mem_filter, List.mem_flatMap] at hm
  obtain ⟨⟨d, -, hd⟩, -⟩ := hm
  exact decimalOrderFrom_pos 2903 4 (d + 1) (by omega) m hd

/-- `m / 10 ^ j = n`: every number listed from `n` has `n` as a decimal prefix. -/
theorem decimalOrderFrom_prefix (N : ℕ) :
    ∀ (fuel n m : ℕ), m ∈ decimalOrderFrom N fuel n → ∃ j, m / 10 ^ j = n
  | 0, _, _, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨0, by simp⟩
      · obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) m hm
        have hd10 : d < 10 := List.mem_range.mp hd
        refine ⟨j + 1, ?_⟩
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hj]
        omega
    · simp at hm

/-- A shorter decimal prefix is at most a tenth of a longer one. -/
theorem prefix_lt {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b) (h : j < j') :
    10 * b ≤ a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hb' : b = a / 10 ^ (t + 1) := by
    rw [← hb, ← ha, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have h10 : 10 ≤ 10 ^ (t + 1) :=
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : a / 10 ^ (t + 1) ≤ a / 10 := Nat.div_le_div_left h10 (by norm_num)
  omega

/-- Two decimal prefixes of the same number with the same number of digits are equal. -/
theorem prefix_unique {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b)
    (hab : a < 10 * b) (hba : b < 10 * a) : a = b := by
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · have := prefix_lt ha hb h
    omega
  · exact ha.symm.trans hb
  · have := prefix_lt hb ha h
    omega

theorem decimalOrderFrom_nodup (N : ℕ) :
    ∀ (fuel n : ℕ), 1 ≤ n → (decimalOrderFrom N fuel n).Nodup
  | 0, _, _ => by simp [decimalOrderFrom]
  | fuel + 1, n, hn => by
    simp only [decimalOrderFrom]
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp h
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) n hd
        have : n / 10 ^ j ≤ n := Nat.div_le_self n _
        omega
      · refine List.nodup_flatMap.mpr
          ⟨fun d _ => decimalOrderFrom_nodup N fuel (10 * n + d) (by omega), ?_⟩
        refine (show (List.range 10).Nodup from List.nodup_range).pairwise_of_forall_ne
          fun d hd d' hd' hne => ?_
        intro m h1 h2
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel _ m h1
        obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N fuel _ m h2
        have hd10 := List.mem_range.mp hd
        have hd'10 := List.mem_range.mp hd'
        have := prefix_unique hj hj' (by omega) (by omega)
        omega
    · simp

/-- The decimal spelling order has no repetition, by its rule. -/
theorem decimalOrder_nodup (N : ℕ) : (decimalOrder N).Nodup := by
  unfold decimalOrder
  refine List.nodup_flatMap.mpr ⟨fun d _ => decimalOrderFrom_nodup N 4 (d + 1) (by omega), ?_⟩
  refine (show (List.range 9).Nodup from List.nodup_range).pairwise_of_forall_ne
    fun d hd d' hd' hne => ?_
  intro m h1 h2
  obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N 4 _ m h1
  obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N 4 _ m h2
  have hd9 := List.mem_range.mp hd
  have hd'9 := List.mem_range.mp hd'
  have := prefix_unique hj hj' (by omega) (by omega)
  omega

theorem stationPositiveQOrder_nodup : stationPositiveQOrder.toList.Nodup := by
  have h : usedQOrder.Nodup := (decimalOrder_nodup 2903).filter _
  have he : stationPositiveQOrder.toList = usedQOrder.map (· - 1) := by
    simp [stationPositiveQOrder]
  rw [he]
  refine h.map_on fun x hx y hy hxy => ?_
  have := usedQOrder_pos x hx
  have := usedQOrder_pos y hy
  omega

theorem nodupMask_of_nodup : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ k ∈ l, m.testBit k = false) →
    nodupMask l m = true
  | [], _, _, _ => rfl
  | k :: ks, m, hl, hm => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hl
    have hmk : m.testBit k = false := hm k (by simp)
    simp only [nodupMask, hmk, Bool.not_false, Bool.true_and]
    refine nodupMask_of_nodup ks _ hks fun j hj => ?_
    have hjk : k ≠ j := fun h => hk (h ▸ hj)
    have hmj : m.testBit j = false := hm j (by simp [hj])
    simp [Nat.testBit_or, hmj, Nat.testBit_two_pow, hjk]

/-- `stationPositiveQOrder` has no repetition: it is the decimal spelling order of the used state
numbers less one (`decimalOrder_nodup`). -/
theorem order_ok : nodupMask stationPositiveQOrder.toList 0 = true :=
  nodupMask_of_nodup _ 0 stationPositiveQOrder_nodup (fun k _ => by simp)

/-- Numerals are injective. -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  have h2 := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa using this

/-- Station names are injective. -/
theorem text_inj (a b : StateName) (h : a.text = b.text) : a = b := by
  cases a with
  | q n =>
    cases b with
    | q m =>
      have h2 := congrArg String.toList h
      simp only [StateName.text, String.toList_append] at h2
      rw [toString_inj (String.toList_injective (List.append_cancel_left h2))]
    | _ => exact absurd h (stateName_text_ne_q n _ (by decide))
  | _ =>
    cases b with
    | q m => exact absurd h.symm (stateName_text_ne_q m _ (by decide))
    | _ => first | rfl | exact absurd h (by decide)

theorem nodupMask_spec : ∀ (l : List ℕ) (m : ℕ), nodupMask l m = true →
    l.Nodup ∧ ∀ k ∈ l, m.testBit k = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | k :: ks, m, h => by
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodupMask_spec ks _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hk => ?_, h1⟩, ?_⟩
    · have := h2 k hk
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have := h2 j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem stationStateNames_nodup : stationStateNames.toList.Nodup := by
  have hq := (nodupMask_spec _ 0 order_ok).1
  unfold stationStateNames
  rw [Array.toList_append, Array.toList_map, List.nodup_append]
  refine ⟨by simp, hq.map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb hab
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hab

theorem station_inj (a b : ℕ) (ha : a < stationNames.size) (hb : b < stationNames.size)
    (h : stationNames[a] = stationNames[b]) : a = b := by
  simp only [stationNames, Array.getElem_map] at h
  have h2 := text_inj _ _ h
  have ha' : a < stationStateNames.toList.length := by simpa [stationNames] using ha
  have hb' : b < stationStateNames.toList.length := by simpa [stationNames] using hb
  rw [← Array.getElem_toList (h := by simpa using ha'),
    ← Array.getElem_toList (h := by simpa using hb')] at h2
  exact (stationStateNames_nodup.getElem_inj_iff).mp h2

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Passes.Cbp.Residue
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

theorem evenTable_data (side : Fin 4) :
    (evenTable side).base.data = cbpData side false := by
  fin_cases side <;> rfl

/-- A Nat-array point fact is transported before constructing a source name;
no decidable equality on the semantic source-name type is needed. -/
theorem nameFromPositive_some (positive : Array Nat) (state value : Nat)
    (hstate : 5 ≤ state) (hvalue : positive[state-5]? = some value) :
    Tile.Construction.Select.PrefixNames.nameFromPositive positive state =
      some (Tile.Construction.Native.CommonSelectSourceDecoder.StateName.q (value+1)) := by
  rw [Tile.Construction.Select.PrefixNames.nameFromPositive,if_neg (by omega),hvalue]
  rfl

/-- The names are point lookups through the already proved source-array getter. -/
theorem halt_name : InstalledCbp.name 2370 = some (.q 518) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2370 517
    (by decide) (by decide +kernel)

theorem bad_name : InstalledCbp.name 2563 = some (.q 692) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2563 691
    (by decide) (by decide +kernel)

theorem minimal_framed : Framed minimalContent := by
  simp [Framed,minimalContent]

theorem minimal_grammar : PhRun ph0 minimalBody ∧
    minimalBody.foldl phStep ph0 = phFin :=
  render_phRun minimalContent minimal_framed minimalMarks rfl

theorem minimal_alphabet : ∀ s ∈ minimalBody, s ∈ selAlphabetF := by decide

theorem minimal_source :
    scanO (selectStep (fun _ => Act.skip)) Data.q0 minimalBody =
      some (minimalOutput,untaken) := by rfl

/-- A successful semantic scan uses the entire encoding, with its actual
12-bit counter-pair symbols retained. -/
theorem actBitsF_length (acts : Nat → Act) :
    ∀ (body : List Sym) (q : SState) (output : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (output,qf) →
      (actBitsF acts q body).length = (body.flatMap encF).length := by
  intro body
  induction body with
  | nil => intro q output qf h; rfl
  | cons s body ih =>
    intro q output qf h
    cases hs : selectStep acts q s with
    | none => simp [scanO,hs] at h
    | some pair =>
      cases hr : scanO (selectStep acts) pair.2 body with
      | none => simp [scanO,hs,hr] at h
      | some result =>
        simp only [actBitsF,hs,List.length_append,List.length_map,
          List.flatMap_cons]
        rw [ih pair.2 result.1 result.2 hr]

theorem encoding_mod (body : List Sym) : (body.flatMap encF).length % 6 = 0 := by
  induction body with
  | nil => rfl
  | cons s body ih =>
    have hs : (encF s).length % 6 = 0 := by cases s <;> simp [encF,enc]
    rw [List.flatMap_cons,List.length_append,Nat.add_mod,hs,ih]

theorem minimal_residue : (minimalPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.skip) minimalBody Data.q0
    minimalOutput untaken minimal_source
  have hmod := encoding_mod minimalBody
  simp only [minimalPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

/-- A successful optional array lookup is necessarily in range. -/
theorem array_some_lt {α : Type} (array : Array α) (index : Nat) (value : α)
    (someValue : array[index]? = some value) : index < array.size := by
  by_contra h
  have absent : array[index]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
  rw [absent] at someValue
  cases someValue

/-- Source-name equality identifies the actual common array index by the
already proved whole-array injectivity theorem. -/
theorem name_index_injective {a b : Nat} {value : InstalledCbp.Name}
    (ha : InstalledCbp.name a = some value) (hb : InstalledCbp.name b = some value) : a = b := by
  have ha' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames a value ha
  have hb' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames b value hb
  change Tile.Construction.Family.SelectSpelling.stationStateNames[a]? = some value at ha
  change Tile.Construction.Family.SelectSpelling.stationStateNames[b]? = some value at hb
  rw [Array.getElem?_eq_getElem ha'] at ha
  rw [Array.getElem?_eq_getElem hb'] at hb
  have same := Option.some.inj (ha.trans hb.symm)
  apply Tile.Construction.Select.SpellInj.station_inj a b
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using ha')
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using hb')
  simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem_map] using
    congrArg Tile.Construction.Native.CommonSelectSourceDecoder.StateName.text same

/-- The named E states are exactly the three fixed installed indices. -/
theorem eState_iff (live : InstalledCbp.LiveKeyTables) (state : Nat) :
    InstalledCbp.EState state ↔ state = 2370 ∨ state = 2563 ∨ state = 2852 := by
  have alignName := (live 0 false).2.2.2.2.2.1 InstalledCbp.LiveKey.align
  constructor
  · rintro (halt | bad | align)
    · exact Or.inl (name_index_injective halt halt_name)
    · exact Or.inr (Or.inl (name_index_injective bad bad_name))
    · exact Or.inr (Or.inr (name_index_injective align alignName.1))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl halt_name
    · exact Or.inr (Or.inl bad_name)
    · exact Or.inr (Or.inr alignName.1)

theorem taken_framed : Framed takenContent := by
  simp [Framed,takenContent,minimalContent]

theorem taken_grammar : PhRun ph0 takenBody ∧ takenBody.foldl phStep ph0 = phFin :=
  render_phRun takenContent taken_framed takenMarks rfl

theorem taken_alphabet : ∀ symbol ∈ takenBody, symbol ∈ selAlphabetF := by decide

theorem taken_source :
    scanO (selectStep (fun _ => Act.take)) Data.q0 takenBody =
      some (takenOutput,takenState) := by rfl

theorem taken_residue : (takenPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.take) takenBody Data.q0
    takenOutput takenState taken_source
  have hmod := encoding_mod takenBody
  simp only [takenPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

/-- A table scan stays in range by its existing option certificate. -/
theorem scan_bound (D : Data) (wf : D.WF) :
    ∀ (pairs : List (Bool × Bool)) (state : Nat), state < D.n →
      (D.tableScan state pairs).1 < D.n := by
  intro pairs
  induction pairs with
  | nil => intro state bound; exact bound
  | cons pair pairs ih =>
    intro state bound
    exact ih _ (wf.pick_lt state bound pair.1 pair.2)

/-- An installed copying row yields the entire finite copying path. -/
theorem copy_path {side : Fin 4} {odd : Bool} (state : Nat)
    (copying : ∀ read, (cbpData side odd).opts state read = [(read,state)])
    (input : List Bool) : InstalledCbp.Path side odd state input input state := by
  induction input with
  | nil => exact .nil state
  | cons read input ih =>
    exact .cons (by simp only [InstalledCbp.Edge,copying,List.mem_singleton]) ih

end Tile.Construction.Passes.Cbp.Residue



end

-- source: Tile.Construction.Passes.Cbp.InstalledClosure
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

/-- The odd elbow keeps the certified data's option and key arrays. -/
theorem parityTable_opts (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.opts = (cbpData side odd).opts := by
  cases odd
  · exact congrArg Data.opts (evenTable_data side)
  · funext s b
    fin_cases side <;> rfl

theorem parityTable_keyOf (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.keyOf = (cbpData side odd).keyOf := by
  cases odd
  · exact congrArg Data.keyOf (evenTable_data side)
  · funext s
    fin_cases side <;> rfl

theorem parityTable_n (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.n = 2904 := by
  fin_cases side <;> cases odd <;> rfl

theorem parityTable_start (side : Fin 4) (odd : Bool) :
    (parityTable side odd).selStart = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem parityTable_keyALIGN (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.keyALIGN = 0 := by
  fin_cases side <;> cases odd <;> rfl

/-- A deterministic certified scan is an unrestricted installed path. -/
theorem scan_path' (side : Fin 4) (odd : Bool) (D : Data) (hWF : D.WF)
    (hopts : D.opts = (cbpData side odd).opts) :
    ∀ (pairs : List (Bool × Bool)) (s : Nat), s < D.n →
      InstalledCbp.Path side odd s (pairs.map Prod.fst) (D.tableScan s pairs).2
        (D.tableScan s pairs).1 := by
  intro pairs
  induction pairs with
  | nil => intro s _; exact InstalledCbp.Path.nil s
  | cons pair pairs ih =>
    intro s hs
    have edge : InstalledCbp.Edge side odd s pair.1 (D.pick s pair.1 pair.2).1
        (D.pick s pair.1 pair.2).2 := by
      unfold InstalledCbp.Edge
      rw [← hopts]
      exact hWF.pick_mem s hs pair.1 pair.2
    exact InstalledCbp.Path.cons edge (ih _ (hWF.pick_lt s hs pair.1 pair.2))

theorem parity_scan_path (side : Fin 4) (odd : Bool) (pairs : List (Bool × Bool)) :
    InstalledCbp.Path side odd 3 (pairs.map Prod.fst)
      ((parityTable side odd).base.data.tableScan 3 pairs).2
      ((parityTable side odd).base.data.tableScan 3 pairs).1 := by
  have hs := (parityTable side odd).sel_start
  rw [parityTable_start] at hs
  exact scan_path' side odd _ (parityTable side odd).base.wf (parityTable_opts side odd) pairs 3 hs

/-- The untaken minimal SELECT body reaches 1173 on either parity. -/
theorem minimal_scan' (side : Fin 4) (odd : Bool) :
    ∃ output, (parityTable side odd).base.data.tableScan 3 minimalPairs = (1173,output) := by
  let T := parityTable side odd
  obtain ⟨start,hstart,hheader,_⟩ :=
    T.selHeaderRun (actBitsF (fun _ => Act.skip) Data.q0 minimalBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.skip) minimalBody ph0 Data.q0 start minimalOutput untaken
    minimal_alphabet minimal_grammar.1 hstart minimal_source
  rw [minimal_grammar.2] at hfinish
  have heq : finish = 1173 := Option.some.inj
    (hfinish.symm.trans (parityTable_untaken side odd))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: minimalOutput.flatMap encF,?_⟩
  have hst : T.selStart = 3 := parityTable_start side odd
  simpa only [hst,minimalPairs] using hheader

theorem minimal_A1' (side : Fin 4) (odd : Bool) : InstalledCbp.A1 side odd 1173 := by
  obtain ⟨output,hscan⟩ := minimal_scan' side odd
  have hp := parity_scan_path side odd minimalPairs
  rw [hscan] at hp
  exact ⟨minimalPairs.map Prod.fst,output,hp,minimal_residue⟩

/-- The single-flag taken SELECT body reaches 2573 on either parity. -/
theorem taken_scan' (side : Fin 4) (odd : Bool) :
    ∃ output, (parityTable side odd).base.data.tableScan 3 takenPairs = (2573,output) := by
  let T := parityTable side odd
  obtain ⟨start,hstart,hheader,_⟩ := T.selHeaderRun
    (actBitsF (fun _ => Act.take) Data.q0 takenBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.take) takenBody ph0 Data.q0 start takenOutput takenState
    taken_alphabet taken_grammar.1 hstart taken_source
  rw [taken_grammar.2] at hfinish
  have heq : finish = 2573 := Option.some.inj
    (hfinish.symm.trans (parityTable_taken side odd))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: takenOutput.flatMap encF,?_⟩
  have hst : T.selStart = 3 := parityTable_start side odd
  simpa only [hst,takenPairs] using hheader

theorem taken_A1' (side : Fin 4) (odd : Bool) : InstalledCbp.A1 side odd 2573 := by
  obtain ⟨output,hscan⟩ := taken_scan' side odd
  have hp := parity_scan_path side odd takenPairs
  rw [hscan] at hp
  exact ⟨takenPairs.map Prod.fst,output,hp,taken_residue⟩

/-- The certified SELECT end theorem gives ALIGN after the taken body. -/
theorem taken_end_path' (live : InstalledCbp.LiveKeyTables) (side : Fin 4) (odd : Bool) :
    ∃ output, InstalledCbp.Path side odd 2573 InstalledCbp.endBits output 2852 := by
  let T := parityTable side odd
  let pairs := (encF Sym.E).map fun read => (read,false)
  have hc := parityTable_taken side odd
  obtain ⟨_,key,_⟩ := Data.selFromCode T.sel_scan T.sel_end (fun _ => Act.skip)
    phFin takenState 2573 hc [] (by simp) trivial rfl [Sym.E] takenState rfl
  have hkey : T.base.data.keyOf (T.base.data.tableScan 2573 pairs).1 = T.base.keyALIGN := by
    rw [Data.tableScan_fst]
    exact key rfl
  have hlt : 2573 < T.base.data.n := by rw [parityTable_n]; decide
  have bound : (T.base.data.tableScan 2573 pairs).1 < T.base.data.n :=
    scan_bound T.base.data T.base.wf pairs 2573 hlt
  have finish : (T.base.data.tableScan 2573 pairs).1 = 2852 := by
    have hk : (cbpData side odd).keyOf (T.base.data.tableScan 2573 pairs).1 = 0 := by
      rw [← parityTable_keyOf side odd]
      exact hkey.trans (parityTable_keyALIGN side odd)
    have hb : (T.base.data.tableScan 2573 pairs).1 < (cbpData side odd).n := by
      rw [(live side odd).1,← parityTable_n side odd]
      exact bound
    exact ((live side odd).2.2.2.2.1 _ hb .align).mp hk
  have hp := scan_path' side odd T.base.data T.base.wf (parityTable_opts side odd)
    pairs 2573 hlt
  rw [finish] at hp
  have input_eq : pairs.map Prod.fst = InstalledCbp.endBits := by rfl
  rw [input_eq] at hp
  exact ⟨_,hp⟩

theorem row_header_bad (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 3 false = [(false,2563)] := by
  fin_cases side <;> cases odd <;> rfl

theorem row_end0 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1173 false = [(false,2546)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end1 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 2546 false = [(false,1135)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end2 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1135 true = [(true,1223)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end3 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1223 false = [(false,1916)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end4 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1916 false = [(false,812)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end5 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 812 false = [(false,2370)] := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- The three named E states copy each bit and keep their state. -/
theorem row_copy (side : Fin 4) (odd : Bool) (state : Nat)
    (named : state = 2370 ∨ state = 2563 ∨ state = 2852) (read : Bool) :
    (cbpData side odd).opts state read = [(read,state)] := by
  rcases named with rfl | rfl | rfl <;> revert side odd read <;> decide +kernel

theorem end_path' (side : Fin 4) (odd : Bool) :
    InstalledCbp.Path side odd 1173 InstalledCbp.endBits InstalledCbp.endBits 2370 := by
  refine InstalledCbp.Path.cons (next := 2546)
    (by simp only [InstalledCbp.Edge,row_end0,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1135)
    (by simp only [InstalledCbp.Edge,row_end1,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1223)
    (by simp only [InstalledCbp.Edge,row_end2,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1916)
    (by simp only [InstalledCbp.Edge,row_end3,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 812)
    (by simp only [InstalledCbp.Edge,row_end4,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 2370)
    (by simp only [InstalledCbp.Edge,row_end5,List.mem_singleton]) ?_
  exact InstalledCbp.Path.nil _

/-- BAD, HALT and ALIGN all occur in the installed E post-image, on both
parities, by actual certified SELECT paths and point rows. -/
theorem eState_post (live : InstalledCbp.LiveKeyTables) (side : Fin 4) (odd : Bool)
    (finish : Nat) (named : InstalledCbp.EState finish) : EPost side odd finish := by
  rcases (eState_iff live finish).mp named with rfl | rfl | rfl
  · exact ⟨1173,InstalledCbp.endBits,minimal_A1' side odd,end_path' side odd⟩
  · have before : InstalledCbp.A1 side odd 2563 :=
      ⟨[false],[false],.cons (by simp only [InstalledCbp.Edge,InstalledCbp.Header.index,
        row_header_bad,List.mem_singleton]) (.nil 2563),by simp⟩
    exact ⟨2563,InstalledCbp.endBits,before,
      copy_path 2563 (row_copy side odd 2563 (Or.inr (Or.inl rfl))) InstalledCbp.endBits⟩
  · obtain ⟨output,ending⟩ := taken_end_path' live side odd
    exact ⟨2573,output,taken_A1' side odd,ending⟩

/-- C6 from the installed inclusion statement and C4's key table. -/
theorem residueAbsorption_of (inclusion : ResiduePostAbsorbed)
    (live : InstalledCbp.LiveKeyTables) : InstalledCbp.ResidueAbsorption := by
  intro side odd
  refine ⟨fun finish => ⟨inclusion side odd finish,eState_post live side odd finish⟩,?_,?_⟩
  · intro state _ named read
    exact row_copy side odd state ((eState_iff live state).mp named) read
  · intro source target named
    rcases named with rfl | rfl | rfl <;> simp [Tile.Construction.Take.Prime.SemTake]

end Tile.Construction.Passes.Cbp.InstalledClosure



end

-- source: Tile.Construction.Passes.Cbp.InstalledContracts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledContracts

open Tile.Construction.Platform.StaticContracts

/-- **C6** on all sides and parities, without the raw quotient. -/
theorem residueAbsorption_proof : InstalledCbp.ResidueAbsorption :=
  Tile.Construction.Passes.Cbp.InstalledClosure.residueAbsorption_of
      Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
    Tile.Construction.Passes.Cbp.Keys.liveKeyTables

end Tile.Construction.Passes.Cbp.InstalledContracts



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.InstalledContracts in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    InstalledCbp.ResidueAbsorption :=
  @Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption_proof
end
