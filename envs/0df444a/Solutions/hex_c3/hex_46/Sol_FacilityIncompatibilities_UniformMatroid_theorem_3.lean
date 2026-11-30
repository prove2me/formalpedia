-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:45:48.428227+00:00
-- url     : https://prove2.me/submissions/9c491ef8-7ad7-492f-a075-dd47418de2e9

import Theorems.hex_bf.hex_2d.Thm_FacilityIncompatibilities_UniformMatroid_LS_ls_spec
import Theorems.hex_1c.hex_e6.Thm_FacilityIncompatibilities_UniformMatroid_LS_parse_correct
import Theorems.hex_62.hex_52.Thm_FacilityIncompatibilities_UniformMatroid_LS_init_glue
import Theorems.hex_f0.hex_24.Thm_FacilityIncompatibilities_UniformMatroid_LS_approx_glue
import Theorems.hex_07.hex_e8.Thm_FacilityIncompatibilities_UniformMatroid_LS_cpu_poly
import Theorems.hex_3a.hex_e9.Thm_FacilityIncompatibilities_UniformMatroid_LS_oracle_protocol_machine_explicit
import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl
theorem frames_two (q s : List Bool) : frames (frame q ++ frame s) = [q, s] := by
  rw [frames_frame_append]
  have hs := frames_frame_append s []
  simp only [List.append_nil, frames_nil] at hs
  rw [hs]
theorem cpu_initial (a b Kc : ℕ) (x : List Bool) :
    cpu a b Kc (OracleDriver.shifted x) = respond (initFromInput a b Kc x) [] := by
  simp [cpu, OracleDriver.shifted]
theorem cpu_continue (a b Kc : ℕ) (α : Bool) (q : List Bool) (s : Micro) :
    cpu a b Kc (OracleDriver.record false α q (microEnc s)) =
      respond (advance a b α s.1 s.2).1 (advance a b α s.1 s.2).2 := by
  simp [cpu, OracleDriver.record, frames_two, Decoder.decode_enc]
theorem cpu_final (a b Kc : ℕ) (α : Bool) (q out : List Bool) :
    cpu a b Kc (OracleDriver.finalRecord α q out) = out := by
  simp [cpu, OracleDriver.finalRecord, frames_two]
theorem natCode_length (k : ℕ) : (QuantumHMMR.natCode k).length ≤ 2 * k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [QuantumHMMR.natCode]
    · rw [QuantumHMMR.natCode]
      have := ih ((k+1)/2) (by omega)
      simp only [List.length_cons]
      omega
theorem readNat_bound (w : List Bool) :
    (readNat w).1 < 2 ^ w.length ∧ (readNat w).2.length ≤ w.length := by
  fun_induction readNat w with
  | case1 => simp
  | case2 rest => simp
  | case3 => simp
  | case4 bit rest r ih =>
    obtain ⟨h1, h2⟩ := ih
    show 2 * (readNat rest).1 + (if bit = true then 1 else 0) < 2 ^ (rest.length + 1 + 1) ∧
      (readNat rest).2.length ≤ rest.length + 1 + 1
    constructor
    · have : (if bit = true then 1 else 0) ≤ 1 := by split <;> omega
      rw [pow_add, pow_add]; simp only [pow_one]; omega
    · omega
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
theorem readRat_bound (w : List Bool) :
    (readRat w).1.2.1 < 2 ^ w.length ∧ (readRat w).1.2.2 < 2 ^ w.length ∧
      (readRat w).2.length ≤ w.length := by
  have h1 := readNat_bound w.tail
  have h2 := readNat_bound (readNat w.tail).2
  have ht : w.tail.length ≤ w.length := by simp
  have p1 : 2 ^ w.tail.length ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) ht
  have p2 : 2 ^ (readNat w.tail).2.length ≤ 2 ^ w.length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [readRat]
  refine ⟨by omega, by omega, by omega⟩
theorem readRats_bound (k : ℕ) (w : List Bool) :
    (readRats k w).1.length = k ∧
    (∀ q ∈ (readRats k w).1, q.2.1 < 2 ^ w.length ∧ q.2.2 < 2 ^ w.length) ∧
      (readRats k w).2.length ≤ w.length := by
  induction k with
  | zero => simp [readRats]
  | succ k ih =>
    have e : readRats (k+1) w = ((readRats k w).1 ++ [(readRat (readRats k w).2).1],
        (readRat (readRats k w).2).2) := by
      simp only [readRats]
      rw [Function.iterate_succ_apply']
    rw [e]
    obtain ⟨hl, hq, hr⟩ := ih
    have hb := readRat_bound (readRats k w).2
    have p : 2 ^ (readRats k w).2.length ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) hr
    refine ⟨by simp [hl], ?_, by show (readRat (readRats k w).2).2.length ≤ w.length; omega⟩
    intro q hqm
    rcases List.mem_append.1 hqm with h | h
    · exact hq q h
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨by omega, by omega⟩
theorem getD_le_of_forall {l : List ℕ} {B d : ℕ} (h : ∀ v ∈ l, v ≤ B) (hd : d ≤ B) (i : ℕ) :
    l.getD i d ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hh : l[i]? with
  | none => simpa using hd
  | some v => simpa using h v (List.mem_of_getElem? hh)
theorem parse_bound (x : List Bool) :
    (parseInput x).1 ≤ x.length ∧ (parseInput x).2.1 ≤ x.length ∧
    (parseInput x).2.2.1.length = (parseInput x).1 * (parseInput x).2.1 ∧
    (∀ v ∈ (parseInput x).2.2.1, v ≤ 2 ^ (x.length * (x.length + 2))) ∧
    (parseInput x).2.2.2 ≤ 2 ^ (x.length * (x.length + 2)) := by
  set X := x.length with hX
  have r1 := readNat_bound x
  have r2 := readNat_bound (readNat x).2
  set n := min (readNat x).1 X
  set m := min (readNat (readNat x).2).1 X
  set w2 := (readNat (readNat x).2).2
  have hw2 : w2.length ≤ X := by omega
  set k := min ((n + m) * (n + m)) X
  have r3 := readRats_bound k w2
  have r4 := readRat_bound (readRats k w2).2
  set tab := (readRats k w2).1
  set fr := (readRat (readRats k w2).2).1
  have pw : 2 ^ w2.length ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hw2
  have pw' : 2 ^ (readRats k w2).2.length ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htab : ∀ q ∈ tab, q.2.1 < 2 ^ X ∧ q.2.2 < 2 ^ X := fun q hq =>
    ⟨by have := (r3.2.1 q hq).1; omega, by have := (r3.2.1 q hq).2; omega⟩
  have hfr1 : fr.2.1 < 2 ^ X := by have := r4.1; omega
  have hfr2 : fr.2.2 < 2 ^ X := by have := r4.2.1; omega
  set L := (tab.map fun q => q.2.2).prod * fr.2.2
  have hprod : (tab.map fun q => q.2.2).prod ≤ (2 ^ X) ^ X := by
    calc (tab.map fun q => q.2.2).prod ≤ (2 ^ X) ^ (tab.map fun q => q.2.2).length :=
          List.prod_le_pow_card _ _ (by
            intro v hv
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
            exact (htab q hq).2.le)
      _ ≤ (2 ^ X) ^ X := by
          apply Nat.pow_le_pow_right (Nat.one_le_two_pow)
          simp only [List.length_map, tab, r3.1]; omega
  have hL : L ≤ 2 ^ (X * X + X) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul hprod hfr2.le
  have key : ∀ c d : ℕ, c < 2 ^ X → c * (L / d) ≤ 2 ^ (X * (X + 2)) := by
    intro c d hc
    calc c * (L / d) ≤ 2 ^ X * 2 ^ (X * X + X) :=
          Nat.mul_le_mul hc.le ((Nat.div_le_self _ _).trans hL)
      _ = 2 ^ (X * (X + 2)) := by rw [← pow_add]; ring_nf
  have e : parseInput x = (n, m, (List.range n).flatMap fun j => (List.range m).map fun i =>
      (tab.getD (j * (n + m) + (n + i)) (false, 0, 1)).2.1 *
        (L / (tab.getD (j * (n + m) + (n + i)) (false, 0, 1)).2.2), fr.2.1 * (L / fr.2.2)) := rfl
  rw [e]
  refine ⟨min_le_right _ _, min_le_right _ _, ?_, ?_, key _ _ hfr1⟩
  · simp
  · intro v hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    obtain ⟨j, _, i, _, rfl⟩ := hv
    apply key
    rw [List.getD_eq_getElem?_getD]
    cases hh : tab[j * (n + m) + (n + i)]? with
    | none => simp
    | some q => simpa using (htab q (List.mem_of_getElem? hh)).1
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
theorem sat_le {m : ℕ} {sig : List ℕ} (h : ∀ v ∈ sig, v ≤ m + 1) (j : ℕ) : sat m sig j ≤ m + 1 :=
  getD_le_of_forall h le_rfl j
theorem pathEnd_snd_le (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) :
    (pathEnd pr u X sig p ans).2 ≤ pr.m := by
  unfold pathEnd
  dsimp only
  generalize hf : List.find? _ _ = o
  cases o with
  | none => simp
  | some ai =>
    have hm := List.mem_of_find?_eq_some hf
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
    obtain ⟨a, _, i, hi, rfl⟩ := hm
    simp only [Option.getD_some]
    omega
theorem backStep_le (pr : Par) (u : ℕ) (sig p : List ℕ) (ans : List Bool) (δ : List ℕ)
    (hsig : ∀ v ∈ sig, v ≤ pr.m + 1) (s : ℕ × List (ℕ × ℕ) × Bool)
    (hs : ∀ e ∈ s.2.1, e.2 ≤ pr.m + 1) :
    ∀ e ∈ (backStep pr u sig p ans δ s).2.1, e.2 ≤ pr.m + 1 := by
  unfold backStep
  split_ifs
  · exact hs
  · generalize List.find? _ _ = o
    cases o with
    | none => simpa using hs
    | some a =>
      intro e he
      simp only [Option.elim_some, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hs e he
      · exact sat_le hsig _
theorem pathUpdates_le (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (hsig : ∀ v ∈ sig, v ≤ pr.m + 1) :
    ∀ e ∈ pathUpdates pr u X sig p ans, e.2 ≤ pr.m + 1 := by
  unfold pathUpdates
  dsimp only
  have h0 : ∀ e ∈ ((pathEnd pr u X sig p ans).1, [pathEnd pr u X sig p ans],
      decide ((pathEnd pr u X sig p ans).1 = u)).2.1, e.2 ≤ pr.m + 1 := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    have := pathEnd_snd_le pr u X sig p ans
    omega
  generalize ((pathEnd pr u X sig p ans).1, [pathEnd pr u X sig p ans],
      decide ((pathEnd pr u X sig p ans).1 = u)) = s at h0
  induction pr.n generalizing s with
  | zero => simpa using h0
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (backStep_le pr u sig p ans _ hsig s h0)
theorem augSig_length (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) :
    (augSig pr u X sig p ans).length = pr.n := by
  simp [augSig]
theorem augSig_le (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (hsig : ∀ v ∈ sig, v ≤ pr.m + 1) : ∀ v ∈ augSig pr u X sig p ans, v ≤ pr.m + 1 := by
  intro v hv
  unfold augSig at hv
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  generalize hf : List.find? _ (pathUpdates pr u X sig p ans) = o
  cases o with
  | none => simpa using sat_le hsig j
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    exact pathUpdates_le pr u X sig p ans hsig e (List.mem_of_find?_eq_some hf)
theorem newPrices_length (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) :
    (newPrices pr u X sig p ans).length = pr.n := by
  simp [newPrices]
theorem newPrices_le (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (B : ℕ) (hp : ∀ v ∈ p, v ≤ B) : ∀ v ∈ newPrices pr u X sig p ans, v ≤ B + big pr := by
  intro v hv
  unfold newPrices at hv
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  have h1 := getD_le_of_forall hp (Nat.zero_le B) j
  split_ifs
  · have := min_le_right ((bf pr u X sig p ans).2 / K2 pr - (bf pr u X sig p ans).1.getD j 0 / K2 pr) (big pr)
    omega
  · omega
theorem toggle_length (m : ℕ) (S : List Bool) (c : ℕ) : (toggle m S c).length = m := by
  simp [toggle]
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
def CurOK (pr : Par) (cur : Cur) : Prop :=
  cur.1.length = pr.m ∧ cur.2.1 ≤ pr.Sinf ∧ cur.2.2.length ≤ pr.n ∧ ∀ v ∈ cur.2.2, v ≤ pr.m + 1
def Inv (pr0 : Par) (st : MS) : Prop :=
  st.1 = pr0 ∧ st.2.1.1 < pr0.Niter ∧ st.2.1.2.1 ≤ pr0.m ∧ st.2.1.2.2.1 ≤ pr0.n ∧
  CurOK pr0 st.2.2.1 ∧
  st.2.2.2.1.length = pr0.m ∧ st.2.2.2.2.1.length = pr0.n ∧ (∀ v ∈ st.2.2.2.2.1, v ≤ pr0.m + 1) ∧
  st.2.2.2.2.2.length = pr0.n ∧ (∀ v ∈ st.2.2.2.2.2, v ≤ st.2.1.2.2.1 * big pr0)
theorem finalize_inv (a b : ℕ) (pr : Par) (ctl : Ctl) (cur : Cur) (X : List Bool) (sig : List ℕ)
    (hit : ctl.1 < pr.Niter) (hc : ctl.2.1 ≤ pr.m) (hcur : CurOK pr cur)
    (hX : X.length = pr.m) (hsigl : sig.length = pr.n) (hsigv : ∀ v ∈ sig, v ≤ pr.m + 1) :
    (finalize a b pr ctl cur X sig).1.1 < pr.Niter ∧
    (finalize a b pr ctl cur X sig).1.2.1 ≤ pr.m ∧
    (finalize a b pr ctl cur X sig).1.2.2.1 = 0 ∧
    CurOK pr (finalize a b pr ctl cur X sig).2.1 ∧
    (finalize a b pr ctl cur X sig).2.2.1.length = pr.m ∧
    (finalize a b pr ctl cur X sig).2.2.2.1.length = pr.n ∧
    (∀ v ∈ (finalize a b pr ctl cur X sig).2.2.2.1, v ≤ pr.m + 1) ∧
    (finalize a b pr ctl cur X sig).2.2.2.2.length = pr.n ∧
    (∀ v ∈ (finalize a b pr ctl cur X sig).2.2.2.2, v = 0) := by
  unfold finalize
  dsimp only
  have hcur' : CurOK pr (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
      then (X, score a b pr X sig, sig) else cur) := by
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := h.2
      refine ⟨hX, ?_, by simp [hsigl], hsigv⟩
      have : score a b pr X sig ≤ cur.2.1 := by
        by_contra hh
        push Not at hh
        have : pr.K * cur.2.1 ≤ pr.K * score a b pr X sig := Nat.mul_le_mul_left _ hh.le
        have : (pr.K - 1) * cur.2.1 ≤ pr.K * cur.2.1 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      exact this.trans hcur.2.1
    · exact hcur
  generalize (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
      then (X, score a b pr X sig, sig) else cur) = cur' at hcur'
  have hc'm : (if decide (ctl.2.1 = pr.m) = true then 0 else ctl.2.1 + 1) ≤ pr.m := by
    split_ifs with h
    · omega
    · simp only [decide_eq_true_eq] at h; omega
  generalize (if decide (ctl.2.1 = pr.m) = true then 0 else ctl.2.1 + 1) = c' at hc'm ⊢
  generalize (!decide (ctl.2.1 = pr.m) &&
      (ctl.2.2.2.1 || feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1))) = mv
  split_ifs with h1 h2
  · simp [toggle_length, hcur', hit, hc'm]
  · simp [toggle_length, hcur', hit, hc'm]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at h2
    simp [toggle_length, hcur']
    omega
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
theorem macroStep_inv (a b : ℕ) (pr0 : Par) (ans : List Bool) (st : MS) (h : Inv pr0 st) :
    Inv pr0 (macroStep a b ans st) := by
  obtain ⟨pr, ctl, cur, X, sig, p⟩ := st
  obtain ⟨hpr, hit, hc, hu, hcur, hX, hsl, hsv, hpl, hpv⟩ := h
  dsimp only at hpr hit hc hu hcur hX hsl hsv hpl hpv
  subst hpr
  unfold macroStep
  dsimp only
  by_cases hd : ctl.2.2.2.2 = true
  · rw [if_pos hd]; exact ⟨rfl, hit, hc, hu, hcur, hX, hsl, hsv, hpl, hpv⟩
  rw [if_neg hd]
  by_cases hu1 : ctl.2.2.1 + 1 < pr.n
  · rw [if_pos hu1]
    have hun : ctl.2.2.1 < pr.n := by omega
    simp only [if_pos hun]
    refine ⟨rfl, hit, hc, by dsimp only; omega, hcur, hX, augSig_length .., augSig_le _ _ _ _ _ _ hsv,
      newPrices_length .., ?_⟩
    have := newPrices_le pr ctl.2.2.1 X sig p ans _ hpv
    intro v hv
    have := this v hv
    dsimp only
    rw [Nat.add_mul, one_mul]; exact this
  · rw [if_neg hu1]
    have hsig' : (if ctl.2.2.1 < pr.n then augSig pr ctl.2.2.1 X sig p ans else sig).length = pr.n ∧
        ∀ v ∈ (if ctl.2.2.1 < pr.n then augSig pr ctl.2.2.1 X sig p ans else sig), v ≤ pr.m + 1 := by
      split_ifs
      · exact ⟨augSig_length .., augSig_le _ _ _ _ _ _ hsv⟩
      · exact ⟨hsl, hsv⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
      finalize_inv a b pr ctl cur X _ hit hc hcur hX hsig'.1 hsig'.2
    refine ⟨rfl, f1, f2, by rw [f3]; exact Nat.zero_le _, f4, f5, f6, f7, f8, ?_⟩
    intro v hv
    rw [f9 v hv]; exact Nat.zero_le _
theorem initMS_inv (a b Kc n m : ℕ) (dist : List ℕ) (F0 : ℕ) :
    Inv (initMS a b Kc n m dist F0).1 (initMS a b Kc n m dist F0) := by
  refine ⟨rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initMS, Par.Niter, Par.m, Par.n, Par.Sinf]
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
theorem augQueries_length (n m u : ℕ) (X : List Bool) (sig : List ℕ) :
    (augQueries n m u X sig).length = n * n + n * m + 1 := by
  simp [augQueries, List.length_flatMap, List.sum_replicate]
  omega
theorem augQueries_mem_length (n m u : ℕ) (X : List Bool) (sig : List ℕ) :
    ∀ q ∈ augQueries n m u X sig, q.length ≤ n := by
  intro q hq
  simp only [augQueries, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton] at hq
  rcases hq with (⟨a, _, b, _, rfl⟩ | ⟨a, _, i, _, rfl⟩) | rfl
  · split_ifs <;> simp [fvec]
  · split_ifs <;> simp [fvec]
  · simp
theorem queries_length_of_not_done (st : MS) (h : isDone st = false) :
    (queries st).length = st.1.n * st.1.n + st.1.n * st.1.m + 1 := by
  unfold queries; unfold isDone at h
  rw [if_neg (by simp [h])]
  exact augQueries_length ..
theorem queries_mem_length (st : MS) : ∀ q ∈ queries st, q.length ≤ st.1.n := by
  unfold queries
  split_ifs
  · simp
  · exact augQueries_mem_length _ _ _ _ _
theorem encNat_len_le (k s : ℕ) (h : k < 2 ^ s) : (encNat k).length ≤ s := by
  rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.2 h
theorem encList_encNat_len (s : ℕ) (l : List ℕ) (h : ∀ v ∈ l, v < 2 ^ s) :
    (encList encNat l).length ≤ l.length * (2 * s + 1) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := encNat_len_le v s (h v (by simp))
    have h2 := ih (fun w hw => h w (by simp [hw]))
    nlinarith
theorem encList_encBool_len (l : List Bool) : (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, ih, encBool_apply]
    simp; ring
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
theorem ar_sq (L X s : ℕ) (h : L ≤ X * X) : L * (2 * s + 1) ≤ 2 * ((X + 1) * (X + 1) * (s + 1)) := by
  have : L * (2 * s + 1) ≤ X * X * (2 * s + 1) := Nat.mul_le_mul_right _ h
  nlinarith
theorem ar_lin (L X s : ℕ) (h : L ≤ X) : L * (2 * s + 1) ≤ 2 * ((X + 1) * (X + 1) * (s + 1)) := by
  have h1 : L ≤ (X + 1) * (X + 1) := h.trans (by nlinarith)
  have h2 : L * (2 * s + 1) ≤ ((X + 1) * (X + 1)) * (2 * (s + 1)) := Nat.mul_le_mul h1 (by omega)
  calc L * (2 * s + 1) ≤ ((X + 1) * (X + 1)) * (2 * (s + 1)) := h2
    _ = 2 * ((X + 1) * (X + 1) * (s + 1)) := by ring
theorem ar_s (X s : ℕ) : s + 1 ≤ (X + 1) * (X + 1) * (s + 1) :=
  Nat.le_mul_of_pos_left _ (by positivity)
theorem ar_X (X s : ℕ) : X + 1 ≤ (X + 1) * (X + 1) * (s + 1) := by
  calc X + 1 ≤ (X + 1) * (X + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ (X + 1) * (X + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (by positivity)
theorem msEnc_len (pr0 : Par) (st : MS) (h : Inv pr0 st) (X s : ℕ) (hn : pr0.n ≤ X)
    (hm : pr0.m ≤ X) (hdl : pr0.dist.length ≤ X * X) (hd : ∀ v ∈ pr0.dist, v < 2 ^ s)
    (hF : pr0.F0 < 2 ^ s) (hK : pr0.K < 2 ^ s) (hN : pr0.Niter < 2 ^ s) (hS : pr0.Sinf < 2 ^ s)
    (hX : X + 1 < 2 ^ s) (hp : X * big pr0 < 2 ^ s) :
    (msEnc st).length ≤ 100 * ((X + 1) * (X + 1) * (s + 1)) := by
  obtain ⟨pr, ⟨it, c, u, mv, dn⟩, ⟨S, sc, sg⟩, ⟨Xc, sig, p⟩⟩ := st
  obtain ⟨hpr, hit, hc, hu, ⟨hSl, hsc, hsgl, hsgv⟩, hXl, hsl, hsv, hpl, hpv⟩ := h
  dsimp only at hpr hit hc hu hSl hsc hsgl hsgv hXl hsl hsv hpl hpv
  subst hpr
  have e1 := encList_encNat_len s pr.dist hd
  have e2 := encNat_len_le _ s hF
  have e3 := encNat_len_le _ s hK
  have e4 := encNat_len_le _ s hN
  have e5 := encNat_len_le _ s hS
  have e6 := encNat_len_le it s (by omega)
  have e7 := encNat_len_le c s (by omega)
  have e8 := encNat_len_le u s (by omega)
  have e9 := encNat_len_le sc s (by omega)
  have e10 := encList_encNat_len s sg (fun v hv => by have := hsgv v hv; omega)
  have e11 := encList_encNat_len s sig (fun v hv => by have := hsv v hv; omega)
  have hpb : ∀ v ∈ p, v < 2 ^ s := by
    intro v hv
    have h1 := hpv v hv
    have h2 : u * big pr ≤ X * big pr := Nat.mul_le_mul_right _ (by omega)
    omega
  have e12 := encList_encNat_len s p hpb
  have b1 := encList_encBool_len S
  have b2 := encList_encBool_len Xc
  simp only [msEnc, parEnc, ctlEnc, curEnc, candEnc, encPair_apply, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, encBool_apply, List.length_cons, List.length_nil]
  have t1 := ar_sq pr.dist.length X s hdl
  have t2 := ar_lin sg.length X s (by rw [Par.n] at hsgl hn; omega)
  have t3 := ar_lin sig.length X s (by rw [Par.n] at hsl hn; omega)
  have t4 := ar_lin p.length X s (by rw [Par.n] at hpl hn; omega)
  have t5 := ar_s X s
  have t6 := ar_X X s
  generalize (X + 1) * (X + 1) * (s + 1) = T at t1 t2 t3 t4 t5 t6 ⊢
  simp only [Par.n, Par.m, Par.dist, Par.F0, Par.K, Par.Niter, Par.Sinf] at *
  omega
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
theorem arith_V (a b Kc Y Q m sumd F0 P : ℕ) (hP : 1 ≤ P) (hQ : Q = Y * Y * P) (hY : 1 ≤ Y)
    (hm : m ≤ Y) (hsum : sumd ≤ Q) (hF : F0 ≤ P) :
    2 * (b * sumd + a * F0 * m) + 1 ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) ∧
    Kc * (m + 1) ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) ∧
    Kc * (m + 1) * (2 * (b * sumd + a * F0 * m) + 1 + 1) + 2 ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) ∧
    Y * (sumd + 1) ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) ∧
    Y ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) ∧
    P ≤ 16 * (a + b + Kc + 1) ^ 2 * (Y * Q) := by
  set C := a + b + Kc + 1 with hC
  have hC1 : 1 ≤ C := by omega
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hPQ : P * Y ≤ Q := by rw [hQ]; nlinarith
  have hYQ : Y ≤ Q := by rw [hQ]; nlinarith
  have hPQ' : P ≤ Q := le_trans (Nat.le_mul_of_pos_right _ hY) hPQ
  have h1 : a * F0 * m ≤ a * Q := by
    have : F0 * m ≤ P * Y := Nat.mul_le_mul hF hm
    calc a * F0 * m = a * (F0 * m) := by ring
      _ ≤ a * Q := Nat.mul_le_mul_left _ (this.trans hPQ)
  have h2 : b * sumd ≤ b * Q := Nat.mul_le_mul_left _ hsum
  have hS : 2 * (b * sumd + a * F0 * m) + 1 ≤ 3 * (C * Q) := by
    have : a * Q + b * Q ≤ C * Q := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ C * Q := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  set Z := Y * Q with hZ
  have hQZ : Q ≤ Z := Nat.le_mul_of_pos_left _ hY
  have hYZ : Y ≤ Z := Nat.le_mul_of_pos_right _ hQ1
  set W := C ^ 2 * Z with hW
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hZW : Z ≤ W := Nat.le_mul_of_pos_left _ (by positivity)
  have hCZ : C * Z ≤ W := Nat.mul_le_mul_right _ hCC
  have hCQ : C * Q ≤ W := (Nat.mul_le_mul_left _ hQZ).trans hCZ
  have hCY : C * Y ≤ W := (Nat.mul_le_mul_left _ hYZ).trans hCZ
  have hCCZ : (C * C) * (Y * Q) = W := by rw [hW, hZ]; ring
  have hK : Kc * (m + 1) ≤ C * (2 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have h16 : 16 * C ^ 2 * Z = 16 * W := by rw [hW]; ring
  rw [h16]
  have hK2 : Kc * (m + 1) ≤ 2 * (C * Y) := by
    have : C * (2 * Y) = 2 * (C * Y) := by ring
    omega
  refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
  · have h3 : Kc * (m + 1) * (2 * (b * sumd + a * F0 * m) + 1 + 1) ≤ (C * (2 * Y)) * (3 * (C * Q) + 1) :=
      Nat.mul_le_mul hK (by omega)
    have h4 : (C * (2 * Y)) * (3 * (C * Q) + 1) = 6 * ((C * C) * (Y * Q)) + 2 * (C * Y) := by ring
    rw [h4, hCCZ] at h3
    omega
  · have : Y * (sumd + 1) ≤ Y * (Q + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : Y * (Q + 1) = Z + Y := by rw [hZ]; ring
    omega
def sB (a b Kc X : ℕ) : ℕ := 16 * (a + b + Kc + 1) ^ 2 + 3 * (X + 1) + X * (X + 2)
theorem V_lt (a b Kc X : ℕ) :
    16 * (a + b + Kc + 1) ^ 2 * ((X + 1) * ((X + 1) * (X + 1) * 2 ^ (X * (X + 2)))) <
      2 ^ sB a b Kc X := by
  have h1 : 16 * (a + b + Kc + 1) ^ 2 < 2 ^ (16 * (a + b + Kc + 1) ^ 2) := Nat.lt_two_pow_self
  have hY : X + 1 < 2 ^ (X + 1) := Nat.lt_two_pow_self
  have h3 : (X + 1) * ((X + 1) * (X + 1)) ≤ 2 ^ (X + 1) * (2 ^ (X + 1) * 2 ^ (X + 1)) :=
    Nat.mul_le_mul hY.le (Nat.mul_le_mul hY.le hY.le)
  have e : (X + 1) * ((X + 1) * (X + 1) * 2 ^ (X * (X + 2))) =
      ((X + 1) * ((X + 1) * (X + 1))) * 2 ^ (X * (X + 2)) := by ring
  rw [e, sB, pow_add, pow_add]
  have e2 : (2 : ℕ) ^ (3 * (X + 1)) = 2 ^ (X + 1) * (2 ^ (X + 1) * 2 ^ (X + 1)) := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [e2]
  have h4 : (X + 1) * ((X + 1) * (X + 1)) * 2 ^ (X * (X + 2)) ≤
      2 ^ (X + 1) * (2 ^ (X + 1) * 2 ^ (X + 1)) * 2 ^ (X * (X + 2)) := Nat.mul_le_mul_right _ h3
  have h5 : 0 < (X + 1) * ((X + 1) * (X + 1)) * 2 ^ (X * (X + 2)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      (Nat.two_pow_pos _)
  calc 16 * (a + b + Kc + 1) ^ 2 * ((X + 1) * ((X + 1) * (X + 1)) * 2 ^ (X * (X + 2)))
      < 2 ^ (16 * (a + b + Kc + 1) ^ 2) * ((X + 1) * ((X + 1) * (X + 1)) * 2 ^ (X * (X + 2))) :=
        Nat.mul_lt_mul_of_pos_right h1 h5
    _ ≤ 2 ^ (16 * (a + b + Kc + 1) ^ 2) *
        (2 ^ (X + 1) * (2 ^ (X + 1) * 2 ^ (X + 1)) * 2 ^ (X * (X + 2))) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring
theorem pr0_bounds (a b Kc : ℕ) (x : List Bool) :
    (initFromInput a b Kc x).1.n ≤ x.length ∧ (initFromInput a b Kc x).1.m ≤ x.length ∧
    (initFromInput a b Kc x).1.dist.length ≤ x.length * x.length ∧
    (∀ v ∈ (initFromInput a b Kc x).1.dist, v < 2 ^ sB a b Kc x.length) ∧
    (initFromInput a b Kc x).1.F0 < 2 ^ sB a b Kc x.length ∧
    (initFromInput a b Kc x).1.K < 2 ^ sB a b Kc x.length ∧
    (initFromInput a b Kc x).1.Niter < 2 ^ sB a b Kc x.length ∧
    (initFromInput a b Kc x).1.Sinf < 2 ^ sB a b Kc x.length ∧
    x.length + 1 < 2 ^ sB a b Kc x.length ∧
    x.length * big (initFromInput a b Kc x).1 < 2 ^ sB a b Kc x.length := by
  obtain ⟨hn, hm, hl, hd, hF⟩ := parse_bound x
  set X := x.length
  have hVlt := V_lt a b Kc X
  set r := parseInput x
  have hsum : r.2.2.1.sum ≤ (X + 1) * (X + 1) * 2 ^ (X * (X + 2)) := by
    have := List.sum_le_card_nsmul r.2.2.1 _ hd
    rw [smul_eq_mul, hl] at this
    have h2 : r.1 * r.2.1 * 2 ^ (X * (X + 2)) ≤ (X + 1) * (X + 1) * 2 ^ (X * (X + 2)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := arith_V a b Kc (X + 1) ((X + 1) * (X + 1) * 2 ^ (X * (X + 2))) r.2.1 r.2.2.1.sum
    r.2.2.2 (2 ^ (X * (X + 2))) Nat.one_le_two_pow rfl (by omega) (by omega) hsum hF
  have hsz : Nat.size (2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1) ≤
      2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have hNi : Kc * (r.2.1 + 1) * (Nat.size (2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1) + 1) + 2 ≤
      Kc * (r.2.1 + 1) * (2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1 + 1) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  refine ⟨hn, hm, by show r.2.2.1.length ≤ X * X; rw [hl]; exact Nat.mul_le_mul hn hm,
    fun v hv => by have := hd v hv; omega, by show r.2.2.2 < _; omega,
    by show Kc * (r.2.1 + 1) < _; omega, ?_, ?_, by omega, ?_⟩
  · show Kc * (r.2.1 + 1) * (Nat.size (2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1) + 1) + 2 < _
    omega
  · show 2 * (b * r.2.2.1.sum + a * r.2.2.2 * r.2.1) + 1 < _
    omega
  · show X * (r.2.2.1.sum + 1) < _
    have : X * (r.2.2.1.sum + 1) ≤ (X + 1) * (r.2.2.1.sum + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl
theorem run_inv {n : ℕ} (M : Matroid (Fin n)) (a b : ℕ) (pr0 : Par) (st0 : MS) (h0 : Inv pr0 st0)
    (k : ℕ) : Inv pr0 ((stepM M a b)^[k] st0) := by
  induction k with
  | zero => exact h0
  | succ k ih => rw [Function.iterate_succ_apply']; exact macroStep_inv a b pr0 _ _ ih
theorem outWord_len (pr0 : Par) (st : MS) (h : Inv pr0 st) :
    (outWord st).length ≤ pr0.m + pr0.n * (2 * pr0.m + 3) := by
  obtain ⟨hpr, -, -, -, ⟨-, -, -, hsv⟩, -⟩ := h
  unfold outWord
  rw [List.length_append, List.length_map, List.length_range, List.length_flatMap, hpr]
  have : ∀ j ∈ List.range pr0.n,
      (QuantumHMMR.natCode (st.2.2.1.2.2.getD j 0)).length ≤ 2 * pr0.m + 3 := by
    intro j _
    have h1 := natCode_length (st.2.2.1.2.2.getD j 0)
    have h2 := getD_le_of_forall hsv (Nat.zero_le (pr0.m + 1)) j
    omega
  have := List.sum_le_card_nsmul ((List.range pr0.n).map fun j =>
    (QuantumHMMR.natCode (st.2.2.1.2.2.getD j 0)).length) (2 * pr0.m + 3) (by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      exact this j hj)
  simp only [List.length_map, List.length_range, smul_eq_mul] at this
  omega
theorem take_append_getD (l : List Bool) (j : ℕ) (hj : j < l.length) :
    l.take j ++ [l.getD j false] = l.take (j + 1) := by
  rw [List.getD_eq_getElem _ _ hj, List.take_add_one, List.getElem?_eq_getElem hj]
  rfl
theorem ansM_getD {n : ℕ} (M : Matroid (Fin n)) (st : MS) (j : ℕ) (hj : j < (queries st).length) :
    (ansM M st).getD j false = indepOracle M ((queries st).getD j []) := by
  unfold ansM
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp
theorem respond_done (st : MS) (ans : List Bool) (h : isDone st = true) :
    respond st ans = OracleDriver.record true false [] (outWord st) := by
  simp [respond, h]
theorem respond_not_done (st : MS) (ans : List Bool) (h : isDone st = false) :
    respond st ans = OracleDriver.record false false ((queries st).getD ans.length [])
      (microEnc (st, ans)) := by
  simp [respond, h]
theorem record_len (d α : Bool) (q s : List Bool) :
    (OracleDriver.record d α q s).length = 2 * q.length + 2 * s.length + 5 := by
  simp [OracleDriver.record, length_frame]; ring
theorem microEnc_len (st : MS) (ans : List Bool) :
    (microEnc (st, ans)).length = 2 * (msEnc st).length + 1 + 3 * ans.length := by
  simp only [microEnc, encPair_apply, List.length_append, length_frame, encList_encBool_len]
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl
theorem trace_core (a b Kc : ℕ) {n : ℕ} (M : Matroid (Fin n)) (st0 : MS) (Nd Q Bv : ℕ)
    (hQ1 : 1 ≤ Q)
    (hQ : ∀ k < Nd, (queries ((stepM M a b)^[k] st0)).length = Q)
    (hpre : ∀ k < Nd, isDone ((stepM M a b)^[k] st0) = false)
    (hdone : isDone ((stepM M a b)^[Nd] st0) = true)
    (hsize : ∀ k j α (q : List Bool), k < Nd → j < Q → q ∈ queries ((stepM M a b)^[k] st0) →
      (OracleDriver.record false α q
        (microEnc ((stepM M a b)^[k] st0, (ansM M ((stepM M a b)^[k] st0)).take j))).length ≤ Bv)
    (hfin : (OracleDriver.record true false [] (outWord ((stepM M a b)^[Nd] st0))).length ≤ Bv) :
    ∀ r k j (input : List Bool), k ≤ Nd → j < Q → (k = Nd → j = 0) → r + j = (Nd - k) * Q →
      input.length ≤ Bv →
      cpu a b Kc input = respond ((stepM M a b)^[k] st0) ((ansM M ((stepM M a b)^[k] st0)).take j) →
      OracleDriver.Trace (cpu a b Kc) (indepOracle M) Bv input (outWord ((stepM M a b)^[Nd] st0)) r := by
  intro r
  induction r with
  | zero =>
    intro k j input hk hj hkj hr hin hcpu
    have hj0 : j = 0 := by
      rcases Nat.eq_zero_or_pos (Nd - k) with h | h
      · exact hkj (by omega)
      · have : Q ≤ (Nd - k) * Q := Nat.le_mul_of_pos_left _ h
        omega
    subst hj0
    have hkN : k = Nd := by
      rcases Nat.eq_zero_or_pos (Nd - k) with h | h
      · omega
      · have : Q ≤ (Nd - k) * Q := Nat.le_mul_of_pos_left _ h
        omega
    subst hkN
    rw [respond_done _ _ hdone] at hcpu
    exact OracleDriver.Trace.done input false [] _ _ hin hfin hcpu (cpu_final a b Kc false [] _)
  | succ r ih =>
    intro k j input hk hj hkj hr hin hcpu
    have hkN : k < Nd := by
      rcases Nat.lt_or_ge k Nd with h | h
      · exact h
      · have hk' : k = Nd := by omega
        have := hkj hk'
        subst hk'
        simp at hr
    have hnd := hpre k hkN
    have hql := hQ k hkN
    set st := (stepM M a b)^[k] st0 with hst
    have htl : ((ansM M st).take j).length = j := by
      rw [List.length_take]; unfold ansM; rw [List.length_map]; omega
    rw [respond_not_done _ _ hnd, htl] at hcpu
    set q := (queries st).getD j [] with hq
    have hqm : q ∈ queries st := by
      rw [hq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    set s := microEnc (st, (ansM M st).take j) with hs
    have hsz : (OracleDriver.record false false q s).length ≤ Bv := hsize k j false q hkN hj hqm
    refine OracleDriver.Trace.query input false q s _ r hin hsz hcpu ?_
    have hsz' : (OracleDriver.record false (indepOracle M q) q s).length ≤ Bv :=
      hsize k j _ q hkN hj hqm
    have hc := cpu_continue a b Kc (indepOracle M q) q (st, (ansM M st).take j)
    have happ : (ansM M st).take j ++ [indepOracle M q] = (ansM M st).take (j + 1) := by
      rw [← ansM_getD M st j (by omega), take_append_getD _ _ (by unfold ansM; rw [List.length_map]; omega)]
    unfold advance at hc
    dsimp only at hc
    rw [happ] at hc
    by_cases hj1 : j + 1 < Q
    · have hl : ((ansM M st).take (j + 1)).length < (queries st).length := by
        rw [List.length_take]; unfold ansM; rw [List.length_map]; omega
      rw [if_pos hl] at hc
      exact ih k (j + 1) _ hk hj1 (fun h => by omega) (by omega) hsz' hc
    · have hl : ¬ ((ansM M st).take (j + 1)).length < (queries st).length := by
        rw [List.length_take]; unfold ansM; rw [List.length_map]; omega
      rw [if_neg hl] at hc
      have hfull : (ansM M st).take (j + 1) = ansM M st := by
        apply List.take_of_length_le; unfold ansM; rw [List.length_map]; omega
      rw [hfull] at hc
      have hnext : macroStep a b (ansM M st) st = (stepM M a b)^[k + 1] st0 := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hnext] at hc
      have hjQ : j + 1 = Q := by omega
      refine ih (k + 1) 0 _ (by omega) (by omega) (fun _ => rfl) ?_ hsz' (by simpa using hc)
      have e : Nd - k = (Nd - (k + 1)) + 1 := by omega
      rw [e, Nat.add_mul, one_mul] at hr
      omega
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS.Trace
open FacilityIncompatibilities.UniformMatroid.LS
theorem arB (X s qn ms aj : ℕ) (hq : qn ≤ X) (hms : ms ≤ 100 * ((X + 1) * (X + 1) * (s + 1)))
    (haj : aj ≤ X * X + X * X + 1) :
    2 * qn + 2 * (2 * ms + 1 + 3 * aj) + 5 ≤ 1000 * ((X + 1) * (X + 1) * (s + 1)) := by
  have h1 : X * X ≤ (X + 1) * (X + 1) * (s + 1) := by
    calc X * X ≤ (X + 1) * (X + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have h2 := ar_X X s
  omega
theorem arF (X m n : ℕ) (hm : m ≤ X) (hn : n ≤ X) (s : ℕ) :
    2 * (m + n * (2 * m + 3)) + 5 ≤ 1000 * ((X + 1) * (X + 1) * (s + 1)) := by
  have h1 : n * (2 * m + 3) ≤ (X + 1) * (X + 1) * 3 := by
    calc n * (2 * m + 3) ≤ (X + 1) * (3 * (X + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = (X + 1) * (X + 1) * 3 := by ring
  have h2 : (X + 1) * (X + 1) ≤ (X + 1) * (X + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 := ar_X X s
  omega
theorem arT (X s Kc Nd n m Ni K sz : ℕ) (hn : n ≤ X) (hm : m ≤ X) (hNd : Nd ≤ (Ni + 1) * (m + 1) * (n + 1))
    (hNi : Ni = K * (sz + 1) + 2) (hK : K = Kc * (m + 1)) (hsz : sz ≤ s) :
    Nd * (n * n + n * m + 1) ≤
      (Kc * (X + 1) * (s + 1) + 3) * ((X + 1) * (X + 1)) * (2 * ((X + 1) * (X + 1)) + 1) := by
  have h1 : Ni + 1 ≤ Kc * (X + 1) * (s + 1) + 3 := by
    subst hNi hK
    have : Kc * (m + 1) * (sz + 1) ≤ Kc * (X + 1) * (s + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega
  have h2 : (m + 1) * (n + 1) ≤ (X + 1) * (X + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : n * n + n * m + 1 ≤ 2 * ((X + 1) * (X + 1)) + 1 := by
    have : n * n ≤ (X + 1) * (X + 1) := Nat.mul_le_mul (by omega) (by omega)
    have : n * m ≤ (X + 1) * (X + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h4 : Nd ≤ (Kc * (X + 1) * (s + 1) + 3) * ((X + 1) * (X + 1)) := by
    calc Nd ≤ (Ni + 1) * (m + 1) * (n + 1) := hNd
      _ = (Ni + 1) * ((m + 1) * (n + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul h1 h2
  exact Nat.mul_le_mul h4 h3
end FacilityIncompatibilities.UniformMatroid.LS.Trace
namespace FacilityIncompatibilities.UniformMatroid.LS
open QAdvFew.PoQOracle.OTM.FiniteControl
theorem cpu_trace (a b Kc : ℕ) : ∃ T B : Polynomial ℕ, ∀ (x : List Bool) {n : ℕ}
    (M : Matroid (Fin n)) (Nd : ℕ), Nd ≤ Nmacro (initFromInput a b Kc x).1 →
    (∀ k < Nd, isDone ((stepM M a b)^[k] (initFromInput a b Kc x)) = false) →
    isDone ((stepM M a b)^[Nd] (initFromInput a b Kc x)) = true →
    ∃ steps ≤ T.eval x.length, OracleDriver.Trace (cpu a b Kc) (indepOracle M) (B.eval x.length)
      (OracleDriver.shifted x) (outWord ((stepM M a b)^[Nd] (initFromInput a b Kc x))) steps := by
  open Trace in
  refine ⟨(Polynomial.C Kc * (Polynomial.X + 1) * (Polynomial.C (16 * (a + b + Kc + 1) ^ 2) +
      3 * (Polynomial.X + 1) + Polynomial.X * (Polynomial.X + 2) + 1) + 3) *
      ((Polynomial.X + 1) * (Polynomial.X + 1)) * (2 * ((Polynomial.X + 1) * (Polynomial.X + 1)) + 1),
    1000 * ((Polynomial.X + 1) * (Polynomial.X + 1) * (Polynomial.C (16 * (a + b + Kc + 1) ^ 2) +
      3 * (Polynomial.X + 1) + Polynomial.X * (Polynomial.X + 2) + 1)), ?_⟩
  intro x n M Nd hNd hpre hdone
  have hTe : ∀ X : ℕ, ((Polynomial.C Kc * (Polynomial.X + 1) * (Polynomial.C (16 * (a + b + Kc + 1) ^ 2) +
      3 * (Polynomial.X + 1) + Polynomial.X * (Polynomial.X + 2) + 1) + 3) *
      ((Polynomial.X + 1) * (Polynomial.X + 1)) * (2 * ((Polynomial.X + 1) * (Polynomial.X + 1)) + 1) :
        Polynomial ℕ).eval X =
      (Kc * (X + 1) * (sB a b Kc X + 1) + 3) * ((X + 1) * (X + 1)) * (2 * ((X + 1) * (X + 1)) + 1) := by
    intro X; simp [sB]
  have hBe : ∀ X : ℕ, (1000 * ((Polynomial.X + 1) * (Polynomial.X + 1) * (Polynomial.C (16 * (a + b + Kc + 1) ^ 2) +
      3 * (Polynomial.X + 1) + Polynomial.X * (Polynomial.X + 2) + 1)) : Polynomial ℕ).eval X =
      1000 * ((X + 1) * (X + 1) * (sB a b Kc X + 1)) := by
    intro X; simp [sB]
  rw [hTe, hBe]
  obtain ⟨hn, hm, hdl, hd, hF, hK, hN, hS, hX1, hbig⟩ := pr0_bounds a b Kc x
  set st0 := initFromInput a b Kc x with hst0
  set pr0 := st0.1 with hpr0
  have h0 : Inv pr0 st0 := initMS_inv a b Kc _ _ _ _
  have hinv := run_inv M a b pr0 st0 h0
  set Q := pr0.n * pr0.n + pr0.n * pr0.m + 1 with hQdef
  have hQ : ∀ k < Nd, (queries ((stepM M a b)^[k] st0)).length = Q := by
    intro k hk
    rw [queries_length_of_not_done _ (hpre k hk), (hinv k).1]
  have hsize : ∀ k j α (q : List Bool), k < Nd → j < Q → q ∈ queries ((stepM M a b)^[k] st0) →
      (OracleDriver.record false α q
        (microEnc ((stepM M a b)^[k] st0, (ansM M ((stepM M a b)^[k] st0)).take j))).length ≤
        1000 * ((x.length + 1) * (x.length + 1) * (sB a b Kc x.length + 1)) := by
    intro k j α q hk hj hq
    rw [record_len, microEnc_len]
    have hql := queries_mem_length _ q hq
    rw [(hinv k).1] at hql
    have hms := msEnc_len pr0 _ (hinv k) x.length (sB a b Kc x.length) hn hm hdl hd hF hK hN hS hX1 hbig
    have htk : ((ansM M ((stepM M a b)^[k] st0)).take j).length ≤ x.length * x.length + x.length * x.length + 1 := by
      have := List.length_take_le j (ansM M ((stepM M a b)^[k] st0))
      have h1 : pr0.n * pr0.n ≤ x.length * x.length := Nat.mul_le_mul hn hn
      have h2 : pr0.n * pr0.m ≤ x.length * x.length := Nat.mul_le_mul hn hm
      omega
    exact arB _ _ _ _ _ (by omega) hms htk
  have hfin : (OracleDriver.record true false [] (outWord ((stepM M a b)^[Nd] st0))).length ≤
      1000 * ((x.length + 1) * (x.length + 1) * (sB a b Kc x.length + 1)) := by
    rw [record_len]
    have := outWord_len pr0 _ (hinv Nd)
    have := arF x.length pr0.m pr0.n hm hn (sB a b Kc x.length)
    simp only [List.length_nil]
    omega
  have hQ1 : 1 ≤ Q := by omega
  refine ⟨Nd * Q, ?_, trace_core a b Kc M st0 Nd Q _ hQ1 hQ hpre hdone hsize hfin (Nd * Q) 0 0 _
    (Nat.zero_le _) hQ1 (fun _ => rfl) (by simp) ?_ ?_⟩
  · have hsz : Nat.size pr0.Sinf ≤ sB a b Kc x.length := Nat.size_le.2 hS
    exact arT x.length _ Kc Nd pr0.n pr0.m pr0.Niter pr0.K (Nat.size pr0.Sinf) hn hm hNd rfl rfl hsz
  · simp only [OracleDriver.shifted, List.length_cons]
    have := ar_X x.length (sB a b Kc x.length)
    omega
  · rw [Trace.cpu_initial]
    simp [hst0]
end FacilityIncompatibilities.UniformMatroid.LS
set_option autoImplicit false
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
  QAdvFew.PoQOracle.OTM.FiniteControl
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : QAdvFew.PoQOracle.OTM) (p : Polynomial ℕ),
      ∀ (E : EncodedInstance) (M : Matroid (Fin E.n)),
        (E.toInstance M).Valid → (E.toInstance M).IsFeasible Finset.univ →
        ∃ t : ℕ, t ≤ p.eval (encode E).length ∧
          T.result (indepOracle M) (encode E) t ≠ none ∧
          ∃ (S : Finset (Fin E.m)) (σ : Fin E.n → Fin E.m),
            T.output (indepOracle M) (encode E) t = encodeSolution S σ ∧
            (E.toInstance M).IsFeasibleAssignment S σ ∧
            ENNReal.ofReal ((E.toInstance M).solCost S σ) ≤
              ENNReal.ofReal (1 + Real.sqrt 2 + ε) * (E.toInstance M).OPT := by
  obtain ⟨a, b, Kc, hKc, hglue⟩ := approx_glue ε hε
  obtain ⟨Mach, q, hM⟩ :=
    FacilityIncompatibilities.UniformMatroid.LS.oracle_protocol_machine_explicit (cpu a b Kc) (cpu_poly a b Kc)
  obtain ⟨Tp, Bp, htr⟩ := cpu_trace a b Kc
  refine ⟨Mach, 3*((Tp+2)*(q.comp Bp+5*Bp+18)+2*Polynomial.X+8)+1, ?_⟩
  intro E M hV hF
  obtain ⟨L, hL, hn, hm, hlen, hd, hf⟩ := parse_correct E
  have hinit := init_glue a b Kc E M hV hF
  have e0 : initFromInput a b Kc (encode E) = initMS a b Kc (parseInput (encode E)).1
      (parseInput (encode E)).2.1 (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2 := rfl
  rw [e0] at hinit
  have hinit' : feasSig (initMS a b Kc (parseInput (encode E)).1 (parseInput (encode E)).2.1
        (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2).1
        (evalCand M (initMS a b Kc (parseInput (encode E)).1 (parseInput (encode E)).2.1
          (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2).1
          (List.replicate (parseInput (encode E)).2.1 true)).1 = true ∧
      score a b (initMS a b Kc (parseInput (encode E)).1 (parseInput (encode E)).2.1
        (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2).1
        (List.replicate (parseInput (encode E)).2.1 true)
        (evalCand M (initMS a b Kc (parseInput (encode E)).1 (parseInput (encode E)).2.1
          (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2).1
          (List.replicate (parseInput (encode E)).2.1 true)).1 ≤
        b * (parseInput (encode E)).2.2.1.sum + a * (parseInput (encode E)).2.2.2 *
          (parseInput (encode E)).2.1 := by
    rw [← hm] at hinit; exact hinit
  obtain ⟨Nd, hNd, hpre, hdone, hpr, S, hcur, hSlen, hSfeas, hloc⟩ :=
    ls_spec a b Kc (parseInput (encode E)).1 (parseInput (encode E)).2.1 M
      (parseInput (encode E)).2.2.1 (parseInput (encode E)).2.2.2 hKc hinit'
  rw [← e0] at hNd hpre hdone hpr hcur hSfeas hloc
  obtain ⟨steps, hsteps, htrace⟩ := htr (encode E) M Nd hNd hpre hdone
  obtain ⟨hres, hout⟩ := hM (indepOracle M) Tp Bp (encode E) _ steps hsteps htrace
  refine ⟨_, le_rfl, ?_, ?_⟩
  · rw [hres]; simp
  rw [hm] at hSlen hloc
  obtain ⟨S', σ, hword, hfeas, happ⟩ := hglue E M hV hF S hSlen hSfeas hloc
  refine ⟨S', σ, ?_, hfeas, happ⟩
  rw [hout, ← hword]
  unfold outWord
  rw [hpr, hcur]
  have hpm : (initFromInput a b Kc (encode E)).1.m = E.m := hm
  have hpn : (initFromInput a b Kc (encode E)).1.n = E.n := hn
  rw [hpm, hpn]
