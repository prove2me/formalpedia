-- Prove2me | solution 1 for UniversalNonstochastic.Main.eq_31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:45:39.828026+00:00
-- url     : https://prove2.me/submissions/45341dcf-f5f5-4b17-be8f-4a0b8d6fa053

import Mathlib
import Definitions.hex_61.hex_9e.Def_UniversalNonstochastic_Main_UniversalMeasure
import Definitions.hex_bc.hex_bf.Def_UniversalNonstochastic_Main_Complexity
import Definitions.hex_f0.hex_76.Def_UniversalNonstochastic_Main_Stochasticity
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def bval : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0
theorem bval_cons (b : Bool) (l : List Bool) : bval (b :: l) = 2 * bval l + (if b then 1 else 0) := rfl
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih =>
    rw [bval_cons, List.length_cons, pow_succ]
    split_ifs <;> omega
theorem exists_bits (s d : ℕ) (h : d < 2 ^ s) : ∃ l : List Bool, l.length = s ∧ bval l = d := by
  induction s generalizing d with
  | zero => exact ⟨[], rfl, by simp at h; simp [bval, h]⟩
  | succ s ih =>
    obtain ⟨l, hl, hv⟩ := ih (d / 2) (by rw [pow_succ] at h; omega)
    refine ⟨(d % 2 == 1) :: l, by simp [hl], ?_⟩
    rw [bval_cons, hv]
    rcases Nat.mod_two_eq_zero_or_one d with h2 | h2 <;> simp [h2] <;> omega
theorem primrec_bval : Primrec bval := by
  have h : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => 2 * p.2 + (if p.1 then 1 else 0)) := by
    refine Primrec₂.mk ?_
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) ?_
    exact Primrec.ite (PrimrecPred.of_eq (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)) (by simp))
      (Primrec.const 1) (Primrec.const 0)
  have := Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => (0 : ℕ)) Primrec.id (Primrec.const 0) h
  exact this.of_eq (fun l => rfl)
theorem primrec_log2 : Primrec (fun n : ℕ => Nat.log 2 n) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrel : PrimrecRel (fun (n k : ℕ) => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp (hpow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  have h2 := Primrec.nat_findGreatest (f := fun n : ℕ => n) Primrec.id hrel
  refine h2.of_eq (fun n => ?_)
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.log_lt_self 2 hn.ne').le
  · intro h0
    have hn : n ≠ 0 := by intro hn; subst hn; simp at h0
    exact Nat.pow_log_le_self 2 hn
  · intro k hk _ hle
    have hn : n ≠ 0 := by intro hn; subst hn; simp at hle
    have := (Nat.le_log_iff_pow_le (by norm_num) hn).2 hle
    omega
def lenOf (y : ℕ) : ℕ := ((Encodable.decode y : Option (List ℕ)).map List.length).getD 0
theorem primrec_lenOf : Primrec lenOf := by
  unfold lenOf
  exact Primrec.option_getD.comp (Primrec.option_map Primrec.decode (Primrec.list_length.comp Primrec.snd).to₂)
    (Primrec.const 0)
theorem lenOf_setCode (Ω : Finset ℕ+) : lenOf (setCode Ω) = Ω.card := by
  simp [lenOf, setCode, Finset.length_sort]
def sortedList (Ω : Finset ℕ+) : List ℕ := (Ω.sort (· ≤ ·)).map fun a : ℕ+ => (a : ℕ)
theorem setCode_eq (Ω : Finset ℕ+) : setCode Ω = Encodable.encode (sortedList Ω) := rfl
theorem sortedList_length (Ω : Finset ℕ+) : (sortedList Ω).length = Ω.card := by
  simp [sortedList, Finset.length_sort]
theorem exists_idx (Ω : Finset ℕ+) (ω : ℕ+) (h : ω ∈ Ω) :
    ∃ i, i < Ω.card ∧ (sortedList Ω)[i]? = some (ω : ℕ) := by
  have hm : ω ∈ Ω.sort (· ≤ ·) := (Finset.mem_sort _).2 h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  refine ⟨i, ?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hi).1
    simpa [Finset.length_sort] using this
  · simp [sortedList, hi]
theorem setCode_singleton (ω : ℕ+) : setCode {ω} = Encodable.encode ([(ω : ℕ)] : List ℕ) := by
  simp [setCode, Finset.sort_singleton]
theorem descLen_le_length {D : Decoder} {x y : ℕ} {p : List Bool} (h : x ∈ D (p, y)) :
    descLen D x y ≤ (p.length : ℕ∞) := by
  exact iInf₂_le p h
theorem exists_of_descLen_ne_top {D : Decoder} {x y : ℕ} (h : descLen D x y ≠ ⊤) :
    ∃ p, x ∈ D (p, y) ∧ (p.length : ℕ∞) = descLen D x y := by
  obtain ⟨p, hp⟩ := ENat.exists_eq_iInf (fun p : List Bool => ⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞))
  by_cases hx : x ∈ D (p, y)
  · refine ⟨p, hx, ?_⟩
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = p.length := by simp [hx]
    rw [← this, hp]; rfl
  · exfalso; apply h
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = ⊤ := by simp [hx]
    rw [this] at hp
    unfold descLen; rw [← hp]
theorem exists_of_descLen_le {D : Decoder} {x y : ℕ} {n : ℕ} (h : descLen D x y ≤ (n : ℕ∞)) :
    ∃ p, x ∈ D (p, y) ∧ p.length ≤ n := by
  have hne : descLen D x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp, hl⟩ := exists_of_descLen_ne_top hne
  exact ⟨p, hp, by rw [← hl] at h; exact_mod_cast h⟩
theorem w_nonneg (m : UniversalSemimeasure) (n : ℕ+) : 0 ≤ m.w n := m.isSemimeasure.1 n
theorem summable_indicator (m : UniversalSemimeasure) (A : Set ℕ+) : Summable (A.indicator m.w) := by
  refine summable_of_sum_le (c := 1) (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n) (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem mass_nonneg (m : UniversalSemimeasure) (A : Set ℕ+) : 0 ≤ mass m A := by
  exact tsum_nonneg (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n)
theorem mass_mono (m : UniversalSemimeasure) {A B : Set ℕ+} (h : A ⊆ B) : mass m A ≤ mass m B := by
  exact Summable.tsum_le_tsum (fun n => Set.indicator_le_indicator_of_subset h (fun i => w_nonneg m i) n)
    (summable_indicator m A) (summable_indicator m B)
theorem mass_le_one (m : UniversalSemimeasure) (A : Set ℕ+) : mass m A ≤ 1 := by
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem sum_le_mass (m : UniversalSemimeasure) (A : Set ℕ+) (s : Finset ℕ+) (hs : ∀ i ∈ s, i ∈ A) :
    ∑ i ∈ s, m.w i ≤ mass m A := by
  have : ∑ i ∈ s, m.w i = ∑ i ∈ s, A.indicator m.w i :=
    Finset.sum_congr rfl (fun i hi => (Set.indicator_of_mem (hs i hi) _).symm)
  rw [this]
  exact (summable_indicator m A).sum_le_tsum s (fun i _ => Set.indicator_nonneg (fun j _ => w_nonneg m j) i)
theorem mass_le_of_sum_le (m : UniversalSemimeasure) (A : Set ℕ+) (C : ℝ)
    (h : ∀ s : Finset ℕ+, (∀ i ∈ s, i ∈ A) → ∑ i ∈ s, m.w i ≤ C) : mass m A ≤ C := by
  classical
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  have : ∑ x ∈ u, A.indicator m.w x = ∑ x ∈ u.filter (· ∈ A), m.w x := by
    rw [Finset.sum_filter]; rfl
  rw [this]
  exact h _ (fun i hi => (Finset.mem_filter.1 hi).2)
theorem tail_antitone (m : UniversalSemimeasure) : Antitone (tail m) := by
  intro a b hab
  exact mass_mono m (fun n (hn : b < ((n : ℕ) : ℝ)) => show a < ((n : ℕ) : ℝ) from lt_of_le_of_lt hab hn)
theorem tail_eq_mass (m : UniversalSemimeasure) (t : ℕ) :
    tail m (t : ℝ) = mass m {n : ℕ+ | t < (n : ℕ)} := by
  unfold tail
  congr 1
  ext n
  simp
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def sdOpt (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (py : List Bool × ℕ) : Option ℕ :=
  let p := py.1
  let y := py.2
  let s := (p.takeWhile id).length
  let r' := p.drop (s + 1)
  let d := bval (r'.take s)
  let rest := r'.drop s
  if s < p.length ∧ s ≤ r'.length ∧ rest.length = f d y then some (g d rest y) else none
def sdDec (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) : Decoder := fun py => (sdOpt f g py : Part ℕ)
theorem tw_append (p t : List Bool) (h : (p.takeWhile id).length < p.length) :
    (p ++ t).takeWhile id = p.takeWhile id := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [List.cons_append, List.takeWhile_cons, id, if_true, List.length_cons] at h ⊢
      rw [ih (by omega)]
theorem tw_rep (s : ℕ) (l : List Bool) :
    (List.replicate s true ++ false :: l).takeWhile id = List.replicate s true := by
  induction s with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]
theorem comp_ite {α σ : Type*} [Primcodable α] [Primcodable σ] {c : α → Prop} [DecidablePred c]
    {f g : α → σ} (hc : Computable fun a => decide (c a)) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if c a then f a else g a :=
  (Computable.cond hc hf hg).of_eq fun a => by by_cases h : c a <;> simp [h]
theorem comp_dec_le {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x ≤ b x) :=
  (Primrec.nat_le.decide.to_comp).comp ha hb
theorem comp_dec_lt {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x < b x) :=
  (Primrec.nat_lt.decide.to_comp).comp ha hb
theorem comp_dec_eq {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x = b x) :=
  (Primrec.eq.decide.to_comp).comp ha hb
theorem comp_and {α : Type*} [Primcodable α] {a b : α → Bool} (ha : Computable a)
    (hb : Computable b) : Computable fun x => (a x && b x) :=
  Primrec.and.to_comp.comp ha hb
theorem sdOpt_some {f : ℕ → ℕ → ℕ} {g : ℕ → List Bool → ℕ → ℕ} {py : List Bool × ℕ} {x : ℕ}
    (h : sdOpt f g py = some x) :
    (py.1.takeWhile id).length < py.1.length ∧
      (py.1.takeWhile id).length ≤ (py.1.drop ((py.1.takeWhile id).length + 1)).length ∧
      ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length).length =
        f (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length)) py.2 := by
  unfold sdOpt at h
  dsimp only at h
  split_ifs at h with hc
  exact hc
theorem sdDec_dom {f : ℕ → ℕ → ℕ} {g : ℕ → List Bool → ℕ → ℕ} {py : List Bool × ℕ}
    (h : (sdDec f g py).Dom) : ∃ x, sdOpt f g py = some x := by
  unfold sdDec at h
  cases hh : sdOpt f g py with
  | none => rw [hh] at h; exact absurd h (by simp)
  | some x => exact ⟨x, rfl⟩
theorem sdDec_partrec (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (hf : Computable₂ f)
    (hg : Computable (fun x : ℕ × List Bool × ℕ => g x.1 x.2.1 x.2.2)) : Partrec (sdDec f g) := by
  refine Computable.ofOption ?_
  have hs : Computable fun py : List Bool × ℕ => (py.1.takeWhile id).length :=
    Primrec.list_length.to_comp.comp ((Primrec.list_takeWhile Primrec.id).to_comp.comp Computable.fst)
  have hr' : Computable fun py : List Bool × ℕ => py.1.drop ((py.1.takeWhile id).length + 1) :=
    Primrec.list_drop.to_comp.comp (Computable.succ.comp hs) Computable.fst
  have hd : Computable fun py : List Bool × ℕ =>
      bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length) :=
    primrec_bval.to_comp.comp (Primrec.list_take.to_comp.comp hs hr')
  have hrest : Computable fun py : List Bool × ℕ =>
      (py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length :=
    Primrec.list_drop.to_comp.comp hs hr'
  have hc := comp_and (comp_dec_lt hs (Primrec.list_length.to_comp.comp Computable.fst))
    (comp_and (comp_dec_le hs (Primrec.list_length.to_comp.comp hr'))
      (comp_dec_eq (Primrec.list_length.to_comp.comp hrest) (hf.comp hd Computable.snd)))
  have hsome : Computable fun py : List Bool × ℕ =>
      some (g (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length))
        ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length) py.2) :=
    Computable.option_some.comp (hg.comp (hd.pair (hrest.pair Computable.snd)))
  refine (Computable.cond hc hsome (Computable.const none)).of_eq fun py => ?_
  unfold sdOpt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : (py.1.takeWhile id).length < py.1.length <;>
  by_cases h2 : (py.1.takeWhile id).length ≤ (py.1.drop ((py.1.takeWhile id).length + 1)).length <;>
  by_cases h3 : ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length).length =
        f (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length)) py.2 <;>
  simp [h1, h2, h3]
theorem sdDec_prefixFree (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) : IsPrefixFree (sdDec f g) := by
  intro y p q hp hq hpq
  obtain ⟨x, hx⟩ := sdDec_dom hp
  obtain ⟨x', hx'⟩ := sdDec_dom hq
  have Hp := sdOpt_some hx
  have Hq := sdOpt_some hx'
  simp only at Hp Hq
  obtain ⟨t, rfl⟩ := hpq
  set s := (p.takeWhile id).length with hsdef
  have hsq : ((p ++ t).takeWhile id).length = s := by rw [tw_append p t Hp.1]
  rw [hsq] at Hq
  have e1 : (p ++ t).drop (s + 1) = p.drop (s + 1) ++ t := List.drop_append_of_le_length (by omega)
  rw [e1] at Hq
  have e2 : (p.drop (s + 1) ++ t).take s = (p.drop (s + 1)).take s :=
    List.take_append_of_le_length Hp.2.1
  have e3 : (p.drop (s + 1) ++ t).drop s = (p.drop (s + 1)).drop s ++ t :=
    List.drop_append_of_le_length Hp.2.1
  rw [e2, e3] at Hq
  have ht : t.length = 0 := by
    have := Hq.2.2
    rw [List.length_append, ← Hp.2.2] at this
    omega
  simp [List.length_eq_zero_iff.1 ht]
theorem sdDec_mem (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (s : ℕ) (db rest : List Bool) (y : ℕ)
    (hdb : db.length = s) (hrest : rest.length = f (bval db) y) :
    g (bval db) rest y ∈ sdDec f g (List.replicate s true ++ false :: (db ++ rest), y) := by
  have key : sdOpt f g (List.replicate s true ++ false :: (db ++ rest), y) =
      some (g (bval db) rest y) := by
    unfold sdOpt
    simp only [tw_rep, List.length_replicate]
    have e1 : (List.replicate s true ++ false :: (db ++ rest)).drop (s + 1) = db ++ rest := by
      have : List.replicate s true ++ false :: (db ++ rest) =
          (List.replicate s true ++ [false]) ++ (db ++ rest) := by simp
      rw [this, List.drop_left' (by simp)]
    rw [e1]
    have e2 : (db ++ rest).take s = db := by rw [← hdb]; simp
    have e3 : (db ++ rest).drop s = rest := by rw [← hdb]; simp
    rw [e2, e3, if_pos]
    refine ⟨by simp, by simp [hdb], hrest⟩
  unfold sdDec
  rw [key]
  simp
noncomputable def uCode (U : OptimalPrefixDecoder) : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.1 U.partrec)
noncomputable def compStep (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (p : List Bool) (n : ℕ) : Option ℕ :=
  if n.unpair.2 ≤ p.length then
    (Nat.Partrec.Code.evaln n.unpair.1 (uCode U) (Encodable.encode (p.take n.unpair.2, (0 : ℕ)))).bind
      (fun z => if (p.drop n.unpair.2).length = f z then g z (p.drop n.unpair.2) else none)
  else none
noncomputable def compDec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ) :
    Decoder := fun py => Nat.rfindOpt (compStep U f g py.1)
theorem uCode_eval (U : OptimalPrefixDecoder) :
    (uCode U).eval = fun n : ℕ => Part.bind (Encodable.decode (α := List Bool × ℕ) n)
      fun a => (U.dec a).map Encodable.encode :=
  Classical.choose_spec (Nat.Partrec.Code.exists_code.1 U.partrec)
theorem mem_U_of_evaln (U : OptimalPrefixDecoder) {k : ℕ} {q : List Bool} {z : ℕ}
    (h : z ∈ Nat.Partrec.Code.evaln k (uCode U) (Encodable.encode (q, (0 : ℕ)))) :
    z ∈ U.dec (q, 0) := by
  have := Nat.Partrec.Code.evaln_sound h
  rw [uCode_eval] at this
  simpa using this
theorem evaln_of_mem_U (U : OptimalPrefixDecoder) {q : List Bool} {z : ℕ} (h : z ∈ U.dec (q, 0)) :
    ∃ k, z ∈ Nat.Partrec.Code.evaln k (uCode U) (Encodable.encode (q, (0 : ℕ))) := by
  apply Nat.Partrec.Code.evaln_complete.1
  rw [uCode_eval]
  simpa using h
theorem compStep_spec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    {p : List Bool} {n x : ℕ} (h : x ∈ compStep U f g p n) :
    ∃ i z, i ≤ p.length ∧ z ∈ U.dec (p.take i, 0) ∧ (p.drop i).length = f z ∧
      g z (p.drop i) = some x := by
  unfold compStep at h
  split_ifs at h with h1
  · rw [Option.mem_def, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h2⟩ := h
    split_ifs at h2 with h3
    exact ⟨_, z, h1, mem_U_of_evaln U hz, h3, h2⟩
  · simp at h
theorem halt_take_unique (U : OptimalPrefixDecoder) {p : List Bool} {i j zi zj : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (hzi : zi ∈ U.dec (p.take i, 0))
    (hzj : zj ∈ U.dec (p.take j, 0)) : i = j := by
  have key : ∀ {i j zi zj : ℕ}, i ≤ p.length → j ≤ p.length → zi ∈ U.dec (p.take i, 0) →
      zj ∈ U.dec (p.take j, 0) → i ≤ j → i = j := by
    intro i j zi zj hi hj hzi hzj h
    have hpre : p.take i <+: p.take j := by
      rw [show p.take i = (p.take j).take i by rw [List.take_take, min_eq_left h]]
      exact List.take_prefix _ _
    have := U.prefixFree 0 _ _ (Part.dom_iff_mem.2 ⟨_, hzi⟩) (Part.dom_iff_mem.2 ⟨_, hzj⟩) hpre
    have := congrArg List.length this
    simp only [List.length_take] at this
    omega
  rcases le_total i j with h | h
  · exact key hi hj hzi hzj h
  · exact (key hj hi hzj hzi h).symm
theorem compStep_computable (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (hf : Computable f) (hg : Computable₂ g) :
    Computable₂ fun (py : List Bool × ℕ) (n : ℕ) => compStep U f g py.1 n := by
  have hp : Computable fun a : (List Bool × ℕ) × ℕ => a.1.1 := Computable.fst.comp Computable.fst
  have hi : Computable fun a : (List Bool × ℕ) × ℕ => a.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hk : Computable fun a : (List Bool × ℕ) × ℕ => a.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have he1 : Computable fun a : (List Bool × ℕ) × ℕ =>
      Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ)) :=
    (Computable.encode (α := List Bool × ℕ)).comp
      ((Primrec.list_take.to_comp.comp hi hp).pair (Computable.const (0 : ℕ)))
  have he2 : Computable fun a : (List Bool × ℕ) × ℕ =>
      ((a.2.unpair.1, uCode U), Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ))) :=
    (hk.pair (Computable.const (uCode U))).pair he1
  have hev : Computable fun a : (List Bool × ℕ) × ℕ =>
      Nat.Partrec.Code.evaln a.2.unpair.1 (uCode U) (Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ))) :=
    by
      have h3 := Nat.Partrec.Code.primrec_evaln.to_comp.comp he2
      refine h3.of_eq ?_
      intro a
      dsimp only
  have hdrop : Computable fun a : (List Bool × ℕ) × ℕ => a.1.1.drop a.2.unpair.2 :=
    Primrec.list_drop.to_comp.comp hi hp
  have h2 : Computable₂ fun (a : (List Bool × ℕ) × ℕ) (z : ℕ) =>
      if (a.1.1.drop a.2.unpair.2).length = f z then g z (a.1.1.drop a.2.unpair.2) else none :=
    comp_ite (comp_dec_eq (Primrec.list_length.to_comp.comp (hdrop.comp Computable.fst))
        (hf.comp Computable.snd))
      (hg.comp Computable.snd (hdrop.comp Computable.fst)) (Computable.const none)
  have H := comp_ite (comp_dec_le hi (Primrec.list_length.to_comp.comp hp))
      (Computable.option_bind hev h2) (Computable.const none)
  exact H
theorem compDec_partrec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (hf : Computable f) (hg : Computable₂ g) : Partrec (compDec U f g) := by
  have H := Partrec.rfindOpt (compStep_computable U f g hf hg)
  exact H
theorem compDec_prefixFree (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ) :
    IsPrefixFree (compDec U f g) := by
  intro y p q hp hq hpq
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hp
  obtain ⟨x', hx'⟩ := Part.dom_iff_mem.1 hq
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hx
  obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hx'
  obtain ⟨i, z, hi, hz, hlen, -⟩ := compStep_spec U f g hn
  obtain ⟨j, z', hj, hz', hlen', -⟩ := compStep_spec U f g hn'
  simp only at hi hj hz hz' hlen hlen'
  obtain ⟨t, rfl⟩ := hpq
  have hz2 : z ∈ U.dec ((p ++ t).take i, 0) := by rwa [List.take_append_of_le_length hi]
  have hij : i = j := halt_take_unique U (by simp; omega) hj hz2 hz'
  subst hij
  have hzz : z = z' := Part.mem_unique hz2 hz'
  subst hzz
  rw [List.drop_append_of_le_length hi, List.length_append, ← hlen] at hlen'
  have ht : t = [] := List.length_eq_zero_iff.1 (by omega)
  simp [ht]
theorem compDec_mem (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    {q : List Bool} {z : ℕ} (hq : z ∈ U.dec (q, 0)) (rest : List Bool) (hr : rest.length = f z)
    {x : ℕ} (hx : g z rest = some x) (y : ℕ) : x ∈ compDec U f g (q ++ rest, y) := by
  obtain ⟨k, hk⟩ := evaln_of_mem_U U hq
  have hstep : x ∈ compStep U f g (q ++ rest) (Nat.pair k q.length) := by
    unfold compStep
    simp only [Nat.unpair_pair, List.length_append, List.take_left, List.drop_left]
    rw [if_pos (by omega)]
    rw [Option.mem_def] at hk
    rw [hk]
    simp [hr, hx]
  have hdom : (compDec U f g (q ++ rest, y)).Dom := Nat.rfindOpt_dom.2 ⟨_, x, hstep⟩
  obtain ⟨x', hx'⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hx'
  obtain ⟨i, z', hi, hz', -, hgx⟩ := compStep_spec U f g hn'
  have hq' : z ∈ U.dec ((q ++ rest).take q.length, 0) := by simpa using hq
  have hiq : i = q.length := halt_take_unique U hi (by simp) hz' hq'
  subst hiq
  have hzz : z' = z := Part.mem_unique hz' hq'
  subst hzz
  simp only [List.drop_left] at hgx
  rw [hx] at hgx
  cases hgx
  exact hx'
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
noncomputable def decSing (U : OptimalPrefixDecoder) : Decoder :=
  compDec U (fun _ => 0) (fun z _ => some (Encodable.encode ([z] : List ℕ)))
theorem eq31_aux (U : OptimalPrefixDecoder) :
    ∃ c₆ : ℕ, ∀ ω : ℕ+, Kset U {ω} ≤ Kobj U ω + c₆ := by
  have hpr : Partrec (decSing U) :=
    compDec_partrec _ _ _ (Computable.const 0)
      ((Primrec.option_some.comp (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
        (Primrec.const ([] : List ℕ))))).to_comp.to₂)
  obtain ⟨c, hc⟩ := U.optimal (decSing U) hpr (compDec_prefixFree _ _ _)
  refine ⟨c, fun ω => ?_⟩
  unfold Kset OptimalPrefixDecoder.K
  rw [setCode_singleton]
  refine (hc _ _).trans ?_
  gcongr
  unfold Kobj OptimalPrefixDecoder.K objCode
  by_cases htop : descLen U.dec (ω : ℕ) noCond = ⊤
  · rw [htop]; exact le_top
  obtain ⟨p, hp, hpl⟩ := exists_of_descLen_ne_top htop
  have hmem : Encodable.encode ([(ω : ℕ)] : List ℕ) ∈ decSing U (p ++ [], noCond) :=
    compDec_mem U _ _ hp [] rfl rfl noCond
  rw [List.append_nil] at hmem
  rw [← hpl]
  exact descLen_le_length hmem
end UNAux
end UniversalNonstochastic.Main
open UniversalNonstochastic.Main in
theorem solution (U : OptimalPrefixDecoder) :
    ∃ c₆ : ℕ, ∀ ω : ℕ+, Kset U {ω} ≤ Kobj U ω + c₆ :=
  UniversalNonstochastic.Main.UNAux.eq31_aux U
