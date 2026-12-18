-- Prove2me | solution 1 for StationaryBipMatching.bg_dynkin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:53.641004+00:00
-- url     : https://prove2.me/submissions/16ad19cf-fb7c-453a-ac11-4edc34d06dac

import Definitions.hex_be.hex_41.Def_SBM_DYN_LibB
import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals
import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy
import Theorems.hex_20.hex_ec.Thm_StationaryBipMatching_rule_policy_admissible

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s t T : ℝ} {π : MatchingPolicy}
def gdplus (V : State n → ℝ) (i : Fin n) (s : State n) := V (incr s i) - V s
def gdminus (V : State n → ℝ) (i : Fin n) (s : State n) := V (decr s i) - V s
def gbShock (π : MatchingPolicy) (V : State n → ℝ) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if kind D ω k = some i then gdplus V i (pop D π (arr D ω k) ω) else 0
def gdShock (π : MatchingPolicy) (V : State n → ℝ) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if Live D π i (dep D ω k) ω k then gdminus V i (pop D π (dep D ω k) ω) else 0
def gshock (D : Instance n) (π : MatchingPolicy) (V : State n → ℝ) (T : ℝ) (ω : RandomSeeds) :=
  (∑ i, tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
    (fun k ω => gdplus V i (pop D π (arr D ω k) ω)) ω)
  + ∑ i, tally D T (fun k ω => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T)
    (fun k ω => gdminus V i (pop D π (dep D ω k) ω)) ω
lemma gpulse_change (h : Path D ω) (hf : feasiblePath D π ω) (ht : t ≤ T) (V : State n → ℝ) :
    (∑ i, pulse D ω T (arr D ω) (gbShock (D:=D) π V ω i) t) +
      (∑ i, pulse D ω T (dep D ω) (gdShock (D:=D) π V ω i) t) =
    V (preNow D π ω t) - V (pop D π t ω) := by
  rw [pre_role]
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    obtain ⟨i,hi⟩ := h.typ k
    have hb : ∀ j, pulse D ω T (arr D ω) (gbShock (D:=D) π V ω j) (arr D ω k) = gbShock (D:=D) π V ω j k :=
      fun _ => pulse_one h.strict.injective _ (h.mem_born.mpr ht)
    have hd (j) : pulse D ω T (dep D ω) (gdShock (D:=D) π V ω j) (arr D ω k) = 0 := by
      by_cases e : ∃ m, dep D ω m = arr D ω k
      · obtain ⟨m,hm⟩ := e
        have eq : m=k := by_contra fun h' => h.dep_arr _ _ h' hm
        subst m
        rw [←hm,pulse_dep h _ (hm.le.trans ht)]
        simp [gdShock,Live,hm]
      exact pulse_none _ _ _ _ e
    rw [pool_birth h hf,role_insert (pool_miss h π k)
      (i:=i) (fun j => by simp [types,hi,eq_comm])]
    simp [hb,hd,gbShock,hi,gdplus,h.pop_role]
  simp only [fun i => pulse_none D ω (gbShock (D:=D) π V ω i) T ha,Finset.sum_const_zero,zero_add]
  by_cases hd : ∃ k, dep D ω k = t
  · obtain ⟨k,rfl⟩ := hd
    obtain ⟨i,hi⟩ := h.typ k
    have hb (j) := pulse_dep h (gdShock (D:=D) π V ω j) ht
    have hk : arr D ω k < dep D ω k :=
      (dep_ge D h.pos k).lt_of_ne (fun e => ha ⟨k,e⟩)
    rw [pool_depart h π hk]
    by_cases hl : k ∈ livePool D π ω (dep D ω k)
    · have hf' := ((h.livePool _ _ _).mp hl).2.2
      rw [role_erase hl (i:=i) (fun j => by simp [types,hi,eq_comm])]
      simp [hb,gdShock,Live,hi,hk,hf',gdminus,h.pop_role]
    · have hf' : ¬Fresh π ω (dep D ω k) k := by simpa [h.livePool,hk] using hl
      simp [hb,gdShock,Live,hf',Finset.erase_eq_of_notMem hl,h.pop_role]
  have he : ¬event D ω t := not_or.mpr ⟨ha,hd⟩
  simp [fun i => pulse_none D ω (gdShock (D:=D) π V ω i) T hd,pool_none h π he,h.pop_role]
lemma gshock_eq (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (V : State n → ℝ) :
    gshock D π V T ω = ∑ t ∈ history D π ω T, (V (preNow D π ω t) - V (pop D π t ω)) := by
  have hs (t) (ht : t ∈ history D π ω T) :=
    gpulse_change h hf ((hist_mem h hf hT).mp ht).2.1 V
  refine Eq.trans ?_ (Finset.sum_congr rfl hs)
  rw [Finset.sum_add_distrib,Finset.sum_comm,
      Finset.sum_comm (s:=history D π ω T)]
  unfold gshock
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    rw [pulse_sum h hf hT _ (fun k => ⟨h.birth k,.inl ⟨k,rfl⟩⟩)]
    unfold tally
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gbShock;split_ifs <;> first | rfl | tauto
  apply Finset.sum_congr rfl;intro i _
  rw [pulse_sum h hf hT _ (fun k => ⟨(h.birth k).trans_le (dep_ge D h.pos k),.inr ⟨k,rfl⟩⟩)]
  unfold tally
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold gdShock;split_ifs <;> first | rfl | tauto
lemma gshock_balance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (V : State n → ℝ) :
    paid D π T ω + V (postNow D π ω T) - V 0 - gshock D π V T ω =
      ∑ t ∈ history D π ω T, ((∑ e ∈ actNow D π ω t, pairReward D ω e)
        + V (postNow D π ω t) - V (preNow D π ω t)) := by
  have he := telescope h hf hT (fun S => V (role (types D ω) S))
  simp only [←post_role,← h.pop_role,show role (types D ω) ∅ = 0 by ext;simp [role]] at he
  rw [paid_split h hf hT,gshock_eq h hf hT]
  have : ∑ x ∈ history D π ω T, ((∑ e ∈ actNow D π ω x, pairReward D ω e) + V (postNow D π ω x) - V (preNow D π ω x))
      = ∑ x ∈ history D π ω T, (∑ e ∈ actNow D π ω x, pairReward D ω e) +
        ∑ x ∈ history D π ω T, (V (postNow D π ω x) - V (pop D π x ω)) -
        ∑ x ∈ history D π ω T, (V (preNow D π ω x) - V (pop D π x ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, he]; ring
lemma gdplus_bound (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (i : Fin n) (s : State n) :
    |gdplus V i s| ≤ 2*C := by
  unfold gdplus; have := hV (incr s i); have := hV s
  rw [abs_le] at *; constructor <;> linarith
lemma gdminus_bound (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (i : Fin n) (s : State n) :
    |gdminus V i s| ≤ 2*C := by
  unfold gdminus; have := hV (decr s i); have := hV s
  rw [abs_le] at *; constructor <;> linarith
lemma ggen_transfer (h : admissible D π) (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (T : ℝ) :
    Transfer T (gshock D π V T) (fun p => gen D V (pop D π p.1 p.2)) := by
  apply Transfer.add
  · exact Transfer.sum fun i => transfer_birth T i ((pop_predict h (adapt h)).comp (gdplus V i))
      ⟨2*C,fun t ω => gdplus_bound V hV i _⟩
  apply Transfer.sum;intro i
  let Q := fun k t ω => Live D π i t ω k
  have hq (k) : Predict D false (fun t ω => if Q k t ω then (1:ℝ≥0∞) else 0) :=
    (Predict.const D false 1).live h (adapt h) i k
  refine (transfer_death (Q:=Q) T i ((pop_predict h (adapt h)).comp (gdminus V i))
    ⟨2*C,fun t ω => gdminus_bound V hV i _⟩ hq (fun _ _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1⟩)).congr
    EventuallyEq.rfl ?_
  have hn := Nat.zero_lt_of_lt i.isLt
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hp
  change Path D p.2 at hp
  change μ D i * (liveCount D π i p.1 p.2).toReal * _ = _
  rw [hp.live_count,hp.pop_eq,ENNReal.toReal_natCast];rfl
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω η : RandomSeeds} {t : ℝ}
def ruleAvail (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : List (ℕ × Fin m) :=
  (List.range q).filterMap fun l =>
    match M.offlineTypeOf ω l with
    | some i =>
      if l ∉ ((ruleHistory M R ω q).image Prod.fst ∪ (ruleHistory M R ω q).image Prod.snd) ∧
          present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l then
        some (l, i) else none
    | none => none
def ruleCoins (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : ℕ → ℝ := fun r =>
  if h : r < (ruleAvail M R ω q).length then Real.exp (-ω (((ruleAvail M R ω q)[r]'h).1, 3))
  else Real.exp (-ω (q, r - (ruleAvail M R ω q).length + 3))
lemma hist_succ (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω (q+1) = match M.onlineTypeOf ω q with
    | none => ruleHistory M R ω q
    | some j => match R j (ruleAvail M R ω q) (ruleCoins M R ω q) with
      | some l => if l ∈ (ruleAvail M R ω q).map Prod.fst then insert (l, q) (ruleHistory M R ω q)
          else ruleHistory M R ω q
      | none => ruleHistory M R ω q := by
  rw [ruleHistory]; rfl
lemma hist_step (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω (q+1) = ruleHistory M R ω q ∨
      ∃ l, ruleHistory M R ω (q+1) = insert (l, q) (ruleHistory M R ω q) := by
  rw [hist_succ]
  split
  · exact .inl rfl
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
lemma hist_lt (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ∀ e ∈ ruleHistory M R ω q, e.2 < q := by
  induction q with
  | zero => simp [ruleHistory]
  | succ q ih =>
    intro e he
    rcases hist_step M R ω q with h | ⟨l, h⟩
    · rw [h] at he; exact (ih e he).trans (Nat.lt_succ_self q)
    · rw [h, Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Nat.lt_succ_self q
      · exact (ih e he).trans (Nat.lt_succ_self q)
lemma hist_mono (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω q ⊆ ruleHistory M R ω (q+1) := by
  rcases hist_step M R ω q with h | ⟨l, h⟩ <;> rw [h]
  exact Finset.subset_insert _ _
lemma hist_mono' (M : Market m k) (R : Rule m k) (ω : RandomSeeds) {a b : ℕ} (hab : a ≤ b) :
    ruleHistory M R ω a ⊆ ruleHistory M R ω b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (hist_mono M R ω b)
lemma hist_iff (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) (e : ℕ × ℕ) :
    e ∈ ruleHistory M R ω q ↔ e.2 < q ∧ e ∈ ruleHistory M R ω (e.2+1) := by
  constructor
  · intro he
    refine ⟨hist_lt M R ω q e he, ?_⟩
    have hq := hist_lt M R ω q e he
    by_contra hn
    have key : ∀ r, e.2 + 1 ≤ r → e ∉ ruleHistory M R ω r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact hn
      | succ r hr ih =>
        rcases hist_step M R ω r with h | ⟨l, h⟩
        · rw [h]; exact ih
        · rw [h, Finset.mem_insert]
          rintro (rfl | h')
          · simp at hr
          · exact ih h'
    exact key q hq he
  · rintro ⟨hq, he⟩
    exact hist_mono' M R ω hq he
lemma offType_prior (M : Market m k) (h : Prior M.toInstance true t ω η) {l : ℕ}
    (hl : arr M.toInstance ω l < t) : M.offlineTypeOf ω l = M.offlineTypeOf η l := by
  have e := (h.birth l (.inl hl)).2
  unfold Market.offlineTypeOf
  rw [show arrivalType _ ω l = arrivalType _ η l from e]
lemma onType_prior (M : Market m k) (h : Prior M.toInstance true t ω η) {l : ℕ}
    (hl : arr M.toInstance ω l < t) : M.onlineTypeOf ω l = M.onlineTypeOf η l := by
  have e := (h.birth l (.inl hl)).2
  unfold Market.onlineTypeOf
  rw [show arrivalType _ ω l = arrivalType _ η l from e]
lemma present_prior (M : Market m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {l q : ℕ} (hlq : l ≤ q)
    (hq : arr M.toInstance ω q < t) :
    present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l ↔
      present M.toInstance η (arrivalTime M.toInstance.toMarkedPoissonData η q) l := by
  have hl : arr M.toInstance ω l < t := (hw.strict.monotone hlq).trans_lt hq
  have e1 := h.birth q (.inl hq)
  have e2 := h.birth l (.inl hl)
  have hd : arr M.toInstance ω q < dep M.toInstance ω l ↔
      arr M.toInstance ω q < dep M.toInstance η l := by
    by_cases e : dep M.toInstance ω l < t ∨ dep M.toInstance η l < t
    · rw [h.leave l e]
    push Not at e
    exact iff_of_true (hq.trans_le e.1) (hq.trans_le e.2)
  unfold present
  rw [← show arrivalTime _ ω q = arrivalTime _ η q from e1.1,
    ← show arrivalTime _ ω l = arrivalTime _ η l from e2.1,
    ← show arrivalType _ ω l = arrivalType _ η l from e2.2]
  unfold arr dep at hd
  simp only [hd]
lemma avail_prior (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t)
    (he : ruleHistory M R ω q = ruleHistory M R η q) :
    ruleAvail M R ω q = ruleAvail M R η q := by
  unfold ruleAvail
  rw [he]
  apply List.filterMap_congr
  intro l hl
  have hlq : l < q := List.mem_range.mp hl
  have hl' : arr M.toInstance ω l < t := (hw.strict hlq).trans hq
  rw [offType_prior M h hl', present_prior M hw h hlq.le hq]
lemma coins_prior (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t)
    (he : ruleHistory M R ω q = ruleHistory M R η q) :
    ruleCoins M R ω q = ruleCoins M R η q := by
  have ha := avail_prior M R hw h hq he
  funext r
  unfold ruleCoins
  rw [← ha]
  split
  · rename_i hr
    have hmem := List.getElem_mem hr
    unfold ruleAvail at hmem
    obtain ⟨l, hl, hl'⟩ := List.mem_filterMap.mp hmem
    have hlq : l < q := List.mem_range.mp hl
    have hfst : ((ruleAvail M R ω q)[r]'hr).1 = l := by
      unfold ruleAvail
      revert hl'
      split
      · split
        · intro hh; rw [← Option.some.inj hh]
        · intro hh; exact absurd hh (by simp)
      · intro hh; exact absurd hh (by simp)
    rw [hfst, show ω (l, 3) = η (l, 3) from h.coins l 0 (.inr ((hw.strict hlq).trans hq))]
  · rw [show ω (q, r - (ruleAvail M R ω q).length + 3) = η (q, _) from h.coins q _ (.inr hq)]
lemma hist_agree (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t) :
    ruleHistory M R ω (q+1) = ruleHistory M R η (q+1) := by
  have hs (q : ℕ) (hq : arr M.toInstance ω q < t)
      (he : ruleHistory M R ω q = ruleHistory M R η q) :
      ruleHistory M R ω (q+1) = ruleHistory M R η (q+1) := by
    rw [hist_succ, hist_succ (ω := η), onType_prior M h hq, avail_prior M R hw h hq he,
      coins_prior M R hw h hq he, he]
  induction q with
  | zero => exact hs 0 hq rfl
  | succ q ih => exact hs _ hq (ih ((hw.strict (Nat.lt_succ_self q)).trans hq))
lemma rule_earlier (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) (e : ℕ × ℕ)
    (hm : Earlier (rulePolicy M R) ω t e) : Earlier (rulePolicy M R) η t e := by
  unfold Earlier rulePolicy at *
  split at hm
  · rename_i he
    have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp hm).1
    have eq := hist_agree M R hw h hlt
    rw [eq] at he
    rw [if_pos he, ← show arrivalTime _ ω e.2 = arrivalTime _ η e.2 from (h.birth _ (.inl hlt)).1]
    exact hm
  · exact absurd hm (not_lt.mpr le_top)
lemma rule_adapt (M : Market m k) (R : Rule m k) (hn : 0 < m + k) :
    Adapt M.toInstance true (rulePolicy M R) :=
  ⟨{ω | Path M.toInstance ω}, path_ae M.toInstance hn, fun t _ _ hw he h e =>
    ⟨rule_earlier M R hw h e, rule_earlier M R he h.swap e⟩⟩
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω : RandomSeeds} {t : ℝ}
def off (s : State (m + k)) : Fin m → ℕ := fun i => s (Fin.castAdd k i)
def usedSet (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : Finset ℕ :=
  (ruleHistory M R ω q).image Prod.fst ∪ (ruleHistory M R ω q).image Prod.snd
lemma offType_iff (M : Market m k) (ω : RandomSeeds) (l : ℕ) (i : Fin m) :
    M.offlineTypeOf ω l = some i ↔ kind M.toInstance ω l = some (Fin.castAdd k i) := by
  unfold Market.offlineTypeOf kind
  cases h : arrivalType M.toInstance.toMarkedPoissonData ω l with
  | none => simp
  | some a =>
    simp only
    constructor
    · intro hh
      split at hh
      · rename_i ha
        obtain rfl := Option.some.inj hh
        simp [Fin.ext_iff]
      · cases hh
    · intro hh
      obtain rfl := Option.some.inj hh
      simp
lemma onType_iff (M : Market m k) (ω : RandomSeeds) (l : ℕ) (j : Fin k) :
    M.onlineTypeOf ω l = some j ↔ kind M.toInstance ω l = some (Fin.natAdd m j) := by
  unfold Market.onlineTypeOf kind
  cases h : arrivalType M.toInstance.toMarkedPoissonData ω l with
  | none => simp
  | some a =>
    simp only
    constructor
    · intro hh
      split at hh
      · rename_i ha
        obtain rfl := Option.some.inj hh
        simp only [Option.some.injEq, Fin.ext_iff, Fin.coe_natAdd]
        omega
      · cases hh
    · intro hh
      obtain rfl := Option.some.inj hh
      simp
lemma onType_none (M : Market m k) (ω : RandomSeeds) (l : ℕ) (i : Fin m)
    (h : kind M.toInstance ω l = some (Fin.castAdd k i)) : M.onlineTypeOf ω l = none := by
  unfold Market.onlineTypeOf
  rw [show arrivalType _ ω l = _ from h]
  simp
lemma life_off (M : Market m k) (i : Fin m) :
    M.toInstance.lifetime (Fin.castAdd k i) ≠ Lifetime.immediate := by
  simp [Market.toInstance, Market.lifetimes]
lemma off_ne_on (i : Fin m) (j : Fin k) : (Fin.castAdd k i : Fin (m+k)) ≠ Fin.natAdd m j := by
  simp only [ne_eq, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd]
  omega
lemma off_normal (M : Market m k) (s : State (m + k)) : off (normal M.toInstance s) = off s := by
  funext i
  simp [off, normal, life_off M i]
lemma pol_val (M : Market m k) (R : Rule m k) (e : ℕ × ℕ) :
    rulePolicy M R e ω = if e ∈ ruleHistory M R ω (e.2+1) then
      ENNReal.ofReal (arr M.toInstance ω e.2) else ⊤ := rfl
lemma fresh_used (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) (q l : ℕ) :
    (∀ e : ℕ × ℕ, e.1 = l ∨ e.2 = l → ENNReal.ofReal (arr M.toInstance ω q) ≤ rulePolicy M R e ω) ↔
      l ∉ usedSet M R ω q := by
  simp only [usedSet, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · intro h
    have key (e : ℕ × ℕ) (he : e ∈ ruleHistory M R ω q) (hl : e.1 = l ∨ e.2 = l) : False := by
      have h1 := h e hl
      have hq := (hist_iff M R ω q e).mp he
      rw [pol_val, if_pos hq.2, ENNReal.ofReal_le_ofReal_iff (hw.birth _).le] at h1
      exact absurd (hw.strict.le_iff_le.mp h1) (not_le.mpr hq.1)
    exact ⟨fun e he hl => key e he (.inl hl), fun e he hl => key e he (.inr hl)⟩
  · rintro ⟨h1, h2⟩ e hl
    rw [pol_val]
    split
    · rename_i he
      rw [ENNReal.ofReal_le_ofReal_iff (hw.birth _).le]
      by_contra hc
      push Not at hc
      have hlt := hw.strict.lt_iff_lt.mp hc
      have hm : e ∈ ruleHistory M R ω q := (hist_iff M R ω q e).mpr ⟨hlt, he⟩
      rcases hl with hl | hl
      · exact h1 e hm hl
      · exact h2 e hm hl
    · exact le_top
lemma mem_avail (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q l : ℕ) (i : Fin m) :
    (l, i) ∈ ruleAvail M R ω q ↔ l < q ∧ M.offlineTypeOf ω l = some i ∧ l ∉ usedSet M R ω q ∧
      present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l := by
  unfold ruleAvail
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hh⟩
    revert hh
    split
    · rename_i i' hi'
      split
      · rename_i hc
        intro hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh)
        exact ⟨List.mem_range.mp ha, hi', hc.1, hc.2⟩
      · intro hh; cases hh
    · intro hh; cases hh
  · rintro ⟨hl, hi, hu, hp⟩
    refine ⟨l, List.mem_range.mpr hl, ?_⟩
    simp only [hi]
    exact if_pos ⟨hu, hp⟩
lemma avail_fst (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ((ruleAvail M R ω q).map Prod.fst).Nodup := by
  unfold ruleAvail
  rw [List.map_filterMap]
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro a a' b ha ha'
  have hh (x : ℕ) (y : ℕ) (hy : y ∈ Option.map Prod.fst (match M.offlineTypeOf ω x with
      | some i => if x ∉ usedSet M R ω q ∧
          present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) x then
            some (x, i) else none
      | none => none)) : y = x := by
    revert hy
    split
    · split
      · intro hy; simp at hy; exact hy.symm
      · intro hy; simp at hy
    · intro hy; simp at hy
  exact (hh a b ha).symm.trans (hh a' b ha')
lemma mem_avB (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) (l : ℕ) (i : Fin m) :
    (l ∈ availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) ∧
      kind M.toInstance ω l = some (Fin.castAdd k i)) ↔ (l, i) ∈ ruleAvail M R ω q := by
  rw [mem_avail, availableBefore, List.mem_filter, List.mem_range, Fire.cutoff_lt hw,
    decide_eq_true_eq, offType_iff, fresh_used M R hw]
  have hq' := (onType_iff M ω q j).mp hq
  constructor
  · rintro ⟨⟨ha, hp, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    exact ⟨lt_of_le_of_ne (hw.strict.le_iff_le.mp ha) hne, hk, hf, hp⟩
  · rintro ⟨hl, hk, hf, hp⟩
    exact ⟨⟨(hw.strict hl).le, hp, hf⟩, hk⟩
lemma pre_off (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) (i : Fin m) :
    off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) i =
      ((ruleAvail M R ω q).map Prod.snd).count i := by
  unfold off
  rw [pre_eq]
  unfold Fire.counts
  have hs : (availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
      (fun l => kind M.toInstance ω l = some (Fin.castAdd k i)) =
      (((ruleAvail M R ω q).filter (fun a => a.2 = i)).map Prod.fst).toFinset := by
    ext l
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, mem_avB M R hw hq l i,
      List.mem_map]
    constructor
    · intro h; exact ⟨(l, i), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
    · rintro ⟨⟨l', i'⟩, ha, rfl⟩
      have := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at this
      rw [← this.2]; exact this.1
  rw [hs, List.toFinset_card_of_nodup, List.length_map, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  · congr 1
  · exact (List.Sublist.map _ List.filter_sublist).nodup (avail_fst M R ω q)
lemma pop_off (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) :
    off (pop M.toInstance (rulePolicy M R) (arr M.toInstance ω q) ω) =
      off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) := by
  funext i
  unfold off
  rw [hw.pop_role, pre_role]
  unfold role
  congr 1
  ext l
  rw [Finset.mem_filter, Finset.mem_filter, hw.livePool, hw.nowPool]
  have hq' := (onType_iff M ω q j).mp hq
  unfold types
  constructor
  · rintro ⟨⟨ha, hd, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    refine ⟨⟨⟨(hw.birth q).le, ha.le, _, hk, .inl (lt_of_le_of_ne hd ?_)⟩, hf⟩, hk⟩
    exact fun h => hw.dep_arr l q hne h.symm
  · rintro ⟨⟨⟨_, ha, i', hk', hd⟩, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    have hi' : i' = Fin.castAdd k i := Option.some.inj (hk'.symm.trans hk)
    subst hi'
    have hd' := hd.resolve_right (fun h => life_off M i h.1)
    exact ⟨⟨lt_of_le_of_ne ha (fun h => hne (hw.strict.injective h)), hd'.le, hf⟩, hk⟩
lemma pol_eq_iff (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) (q : ℕ) (e : ℕ × ℕ) :
    rulePolicy M R e ω = ENNReal.ofReal (arr M.toInstance ω q) ↔
      e.2 = q ∧ e ∈ ruleHistory M R ω (q+1) := by
  rw [pol_val]
  split
  · rename_i he
    rw [ENNReal.ofReal_eq_ofReal_iff (hw.birth _).le (hw.birth _).le]
    constructor
    · intro h
      have := hw.strict.injective h
      exact ⟨this, this ▸ he⟩
    · rintro ⟨rfl, _⟩; rfl
  · rename_i he
    constructor
    · intro h; exact absurd h ENNReal.top_ne_ofReal
    · rintro ⟨rfl, h⟩; exact absurd h he
lemma hist_online (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (e : ℕ × ℕ)
    (he : e ∈ ruleHistory M R ω (e.2+1)) : M.onlineTypeOf ω e.2 ≠ none := by
  intro hn
  rw [hist_succ, hn] at he
  exact absurd (hist_lt M R ω _ e he) (lt_irrefl _)
lemma act_empty (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) (ht : 0 ≤ t)
    (hno : ∀ q, M.onlineTypeOf ω q ≠ none → arr M.toInstance ω q ≠ t) :
    actNow M.toInstance (rulePolicy M R) ω t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  rw [act_iff hw hf ht, pol_val] at he
  split at he
  · rename_i hm
    exact hno e.2 (hist_online M R ω e hm)
      ((ENNReal.ofReal_eq_ofReal_iff (hw.birth _).le ht).mp he)
  · exact ENNReal.top_ne_ofReal he
lemma act_online (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) :
    actNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) =
      match R j (ruleAvail M R ω q) (ruleCoins M R ω q) with
      | some l => if l ∈ (ruleAvail M R ω q).map Prod.fst then {(l, q)} else ∅
      | none => ∅ := by
  ext e
  rw [act_iff hw hf (hw.birth q).le, pol_eq_iff M R hw q e, hist_succ, hq]
  have hlt (e : ℕ × ℕ) (h : e ∈ ruleHistory M R ω q) : e.2 ≠ q := (hist_lt M R ω q e h).ne
  simp only
  rcases hR : R j (ruleAvail M R ω q) (ruleCoins M R ω q) with _ | l
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro h2 h; exact hlt e h h2
  · by_cases hl : l ∈ (ruleAvail M R ω q).map Prod.fst
    · simp only [if_pos hl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h2, h | h⟩
        · exact h
        · exact absurd h2 (hlt e h)
      · rintro rfl; exact ⟨rfl, .inl rfl⟩
    · simp only [if_neg hl, Finset.notMem_empty, iff_false, not_and]
      intro h2 h; exact hlt e h h2
lemma post_off_none (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) (ht : 0 ≤ t)
    (ha : actNow M.toInstance (rulePolicy M R) ω t = ∅) :
    off (postNow M.toInstance (rulePolicy M R) ω t) =
      off (preNow M.toInstance (rulePolicy M R) ω t) := by
  rw [Fire.post_eq hw hf ht, off_normal, ha, pre_eq]
  congr 2
  unfold Fire.left
  exact Finset.filter_true_of_mem (fun x _ => by simp [Fire.free])
lemma post_off_one (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) {q l : ℕ} {j : Fin k} {i : Fin m}
    (hq : M.onlineTypeOf ω q = some j)
    (ha : actNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) = {(l, q)})
    (hl : (l, i) ∈ ruleAvail M R ω q) :
    off (postNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) =
      Function.update (off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q))) i
        (off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) i - 1) := by
  obtain ⟨hA, hk⟩ := (mem_avB M R hw hq l i).mpr hl
  have hq' := (onType_iff M ω q j).mp hq
  rw [Fire.post_eq hw hf (hw.birth q).le, off_normal, ha, pre_eq]
  funext i'
  unfold off Fire.counts Fire.left
  rw [Finset.filter_filter]
  by_cases hii : i' = i
  · subst hii
    rw [Function.update_self]
    have : (availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
        (fun x => Fire.free {(l, q)} x ∧ kind M.toInstance ω x = some (Fin.castAdd k i')) =
        ((availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
        (fun x => kind M.toInstance ω x = some (Fin.castAdd k i'))).erase l := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Fire.free, Finset.mem_singleton,
        forall_eq, ne_eq]
      constructor
      · rintro ⟨hx, ⟨h1, h2⟩, h3⟩; exact ⟨fun h => h1 h.symm, hx, h3⟩
      · rintro ⟨h1, hx, h3⟩
        refine ⟨hx, ⟨fun h => h1 h.symm, fun h => ?_⟩, h3⟩
        subst h; rw [hq'] at h3; exact off_ne_on i' j (Option.some.inj h3).symm
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, hk⟩)]
  · rw [Function.update_of_ne hii]
    congr 1
    ext x
    simp only [Finset.mem_filter, Fire.free, Finset.mem_singleton, forall_eq, ne_eq]
    constructor
    · rintro ⟨hx, _, h3⟩; exact ⟨hx, h3⟩
    · rintro ⟨hx, h3⟩
      refine ⟨hx, ⟨fun h => ?_, fun h => ?_⟩, h3⟩
      · subst h; rw [hk] at h3
        exact hii (Fin.castAdd_injective _ _ (Option.some.inj h3)).symm
      · subst h; rw [hq'] at h3; exact off_ne_on i' j (Option.some.inj h3).symm
lemma reward_pair (M : Market m k) {l q : ℕ} {i : Fin m} {j : Fin k}
    (hl : kind M.toInstance ω l = some (Fin.castAdd k i))
    (hq : kind M.toInstance ω q = some (Fin.natAdd m j)) :
    pairReward M.toInstance ω (l, q) = M.reward i j := by
  unfold pairReward
  rw [show arrivalType _ ω l = _ from hl, show arrivalType _ ω q = _ from hq]
  simp [Market.toInstance, Market.pairRewardFn]
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}
def setBlock (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) : RandomSeeds :=
  fun s => if s.1 = q ∧ 3 ≤ s.2 then u (s.2 - 3) else ω s
def blockLaw : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unitLaw)
instance block_prob : IsProbabilityMeasure blockLaw := by unfold blockLaw; infer_instance
instance uniform_prob' : IsProbabilityMeasure uniformLaw := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Icc 0 1)))
  infer_instance
def coinsOf (q : ℕ) (ω : RandomSeeds) : ℕ → ℝ := fun l => Real.exp (-ω (q, l+3))
lemma measurable_setBlock (q : ℕ) :
    Measurable (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2) := by
  refine measurable_pi_iff.mpr fun s => ?_
  unfold setBlock
  by_cases h : s.1 = q ∧ 3 ≤ s.2
  · simp only [h, and_self, if_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, if_false]
    exact (measurable_pi_apply _).comp measurable_fst
lemma pres_setBlock (q : ℕ) :
    MeasurePreserving (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2)
      (seedLaw.prod blockLaw) seedLaw := by
  refine ⟨measurable_setBlock q, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setBlock q) (MeasurableSet.pi s.countable_toSet fun j _ => h j)]
  let blk : Seed → Prop := fun i => i.1 = q ∧ 3 ≤ i.2
  let sA := s.filter (fun i => ¬ blk i)
  let sB := (s.filter blk).image (fun i => i.2 - 3)
  let t' : ℕ → Set ℝ := fun c => t (q, c + 3)
  have he : (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2) ⁻¹' (s : Set Seed).pi t =
      ((sA : Set Seed).pi t) ×ˢ ((sB : Set ℕ).pi t') := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, sA, sB, t',
      Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨fun i ⟨hi, hb⟩ => ?_, fun c ⟨i, ⟨hi, hb⟩, hc⟩ => ?_⟩
      · have := hp i hi; simpa [setBlock, blk, hb] using this
      · have := hp i hi
        obtain ⟨i1, i2⟩ := i
        simp only [blk] at hb
        obtain ⟨rfl, hb2⟩ := hb
        subst hc
        have e : i2 - 3 + 3 = i2 := by omega
        simp only [setBlock, true_and, hb2, if_true] at this
        rw [e]; exact this
    · rintro ⟨hA, hB⟩ i hi
      by_cases hb : blk i
      · have := hB (i.2 - 3) ⟨i, ⟨hi, hb⟩, rfl⟩
        obtain ⟨i1, i2⟩ := i
        simp only [blk] at hb
        obtain ⟨rfl, hb2⟩ := hb
        have e : i2 - 3 + 3 = i2 := by omega
        simp only [setBlock, true_and, hb2, if_true]
        rw [e] at this; exact this
      · have := hA i ⟨hi, hb⟩
        simp only [setBlock]
        rw [if_neg hb]; exact this
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  have hB : blockLaw ((sB : Set ℕ).pi t') = ∏ c ∈ sB, unitLaw (t' c) :=
    Measure.infinitePi_pi (fun _ : ℕ => unitLaw) (fun c _ => h _)
  rw [he, Measure.prod_prod, hM, hB]
  have hinj : Set.InjOn (fun i : Seed => i.2 - 3) (s.filter blk : Set Seed) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb e
    simp only [Finset.coe_filter, Set.mem_setOf_eq, blk] at ha hb
    simp only at e
    ext
    · simp only; rw [ha.2.1, hb.2.1]
    · simp only; omega
  rw [Finset.prod_image hinj, ← Finset.prod_filter_not_mul_prod_filter s blk]
  congr 1
  apply Finset.prod_congr rfl
  rintro ⟨a1, a2⟩ ha
  simp only [Finset.mem_filter, blk] at ha
  obtain ⟨_, rfl, h2⟩ := ha
  simp only [t']
  rw [show a2 - 3 + 3 = a2 by omega]
lemma refresh_block (q : ℕ) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ u, g (setBlock q ω u) ∂blockLaw ∂seedLaw := by
  rw [← (pres_setBlock q).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setBlock q)).aemeasurable
lemma refreshed_block (q : ℕ) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂blockLaw, P (setBlock q ω u) :=
  Measure.ae_ae_of_ae_prod ((pres_setBlock q).quasiMeasurePreserving.ae h)
lemma arr_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    arr D (setBlock q ω u) k = arr D ω k := by
  apply Finset.sum_congr rfl
  intro j _
  simp [setBlock]
lemma kind_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    kind D (setBlock q ω u) k = kind D ω k := by
  simp [kind, arrivalType, setBlock]
lemma dep_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    dep D (setBlock q ω u) k = dep D ω k := by
  unfold dep departureTime
  rw [show arrivalTime _ _ _ = _ from arr_block D q ω u k,
    show arrivalType _ _ _ = _ from kind_block D q ω u k]
  simp [setBlock]
lemma coins_block (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) :
    coinsOf q (setBlock q ω u) = fun l => Real.exp (-u l) := by
  funext l; simp [coinsOf, setBlock]
lemma prior_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) {t : ℝ}
    (ht : t ≤ arr D ω q) : Prior D true t (setBlock q ω u) ω := by
  refine ⟨fun k _ => ⟨arr_block D q ω u k, kind_block D q ω u k⟩, fun k _ => dep_block D q ω u k,
    fun k l hk => ?_⟩
  have hkq : k ≠ q := by
    rintro rfl
    rcases hk with hk | hk
    · simp at hk
    · rw [arr_block] at hk; exact absurd ht (not_le.mpr hk)
  simp [setBlock, hkq]
lemma unit_ac : unitLaw ≪ (volume : Measure ℝ) := by
  unfold unitLaw expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _
lemma unit_lt (u : ℝ) : unitLaw {x | Real.exp (-x) < u} = ENNReal.ofReal (max 0 (min u 1)) := by
  rcases le_or_gt u 0 with hu | hu
  · have : {x : ℝ | Real.exp (-x) < u} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hu.trans (Real.exp_pos _).le
    rw [this, measure_empty, max_eq_left ((min_le_left _ _).trans hu), ENNReal.ofReal_zero]
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [min_eq_left hu1, max_eq_right hu.le]
    conv_rhs => rw [← coin hu.le hu1]
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [min_eq_right hu1.le, max_eq_right zero_le_one, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    have h1 := coin (u := 1) zero_le_one le_rfl
    have h1' : unitLaw {x : ℝ | Real.exp (-x) < 1} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    rw [← h1']
    exact measure_mono fun x (hx : Real.exp (-x) < 1) => show Real.exp (-x) < u from hx.trans hu1
lemma unit_le (a : ℝ) : unitLaw {x | Real.exp (-x) ≤ a} = unitLaw {x | Real.exp (-x) < a} := by
  refine le_antisymm ?_ (measure_mono fun x (hx : Real.exp (-x) < a) => show Real.exp (-x) ≤ a from hx.le)
  have hs : {x : ℝ | Real.exp (-x) ≤ a} ⊆ {x | Real.exp (-x) < a} ∪ {-Real.log a} := by
    intro x hx
    rcases (show Real.exp (-x) ≤ a from hx).lt_or_eq with h | h
    · exact .inl h
    · right; simp only [Set.mem_singleton_iff]; rw [← h, Real.log_exp, neg_neg]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [unit_ac (Real.volume_singleton (a := -Real.log a)), add_zero]
lemma unit_map : unitLaw.map (fun x => Real.exp (-x)) = (volume : Measure ℝ).restrict (Icc 0 1) := by
  have hm : Measurable (fun x : ℝ => Real.exp (-x)) := by fun_prop
  haveI : IsFiniteMeasure (unitLaw.map (fun x => Real.exp (-x))) := inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply' measurableSet_Icc]
  have e1 : (fun x : ℝ => Real.exp (-x)) ⁻¹' Iic a = {x | Real.exp (-x) ≤ a} := rfl
  have e2 : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 (min a 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
  rw [e1, unit_le, unit_lt, e2, Real.volume_Icc, sub_zero]
  rcases le_total 0 (min a 1) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
lemma block_map : blockLaw.map (fun u l => Real.exp (-u l)) = uniformLaw := by
  unfold blockLaw uniformLaw
  refine (Measure.infinitePi_map_pi (fun _ : ℕ => unitLaw) (f := fun _ (x:ℝ) => Real.exp (-x)) (fun _ => by fun_prop)).trans ?_
  congr 1
  funext _
  exact unit_map
lemma lint_coins {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ u, Φ (fun l => Real.exp (-u l)) ∂blockLaw) = ∫⁻ v, Φ v ∂uniformLaw := by
  rw [← block_map, lintegral_map hΦ (by fun_prop)]
lemma coin_factor {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {F : ℝ → RandomSeeds → α} (hF : Predict D true F) (Φ : α → (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : ∀ a, Measurable (Φ a)) (i : Fin n) (q : ℕ) :
    (∫⁻ ω, (if kind D ω q = some i then Φ (F (arr D ω q) ω) (coinsOf q ω) else 0) ∂seedLaw) =
      ∫⁻ ω, (if kind D ω q = some i then ∫⁻ v, Φ (F (arr D ω q) ω) v ∂uniformLaw else 0) ∂seedLaw := by
  have mΦ : Measurable (fun p : α × (ℕ → ℝ) => Φ p.1 p.2) :=
    measurable_from_prod_countable_right (fun a => hΦ a)
  have mF : Measurable (fun ω => F (arr D ω q) ω) := hF.meas.comp ((arr_meas D q).prodMk measurable_id)
  have mc : Measurable (coinsOf q) := by
    refine measurable_pi_iff.mpr fun l => ?_
    unfold coinsOf; fun_prop
  have mk : MeasurableSet {ω | kind D ω q = some i} := measurableSet_eq_fun (kind_meas D q) measurable_const
  have mg : Measurable (fun ω => if kind D ω q = some i then Φ (F (arr D ω q) ω) (coinsOf q ω) else 0) :=
    Measurable.ite mk (mΦ.comp (mF.prodMk mc)) measurable_const
  rw [refresh_block q mg]
  obtain ⟨S, hS, hinv⟩ := hF.inv
  apply lintegral_congr_ae
  filter_upwards [hS, refreshed_block q hS] with ω hω hb
  have e : ∀ᵐ u ∂blockLaw, (if kind D (setBlock q ω u) q = some i then
      Φ (F (arr D (setBlock q ω u) q) (setBlock q ω u)) (coinsOf q (setBlock q ω u)) else 0) =
      (if kind D ω q = some i then Φ (F (arr D ω q) ω) (fun l => Real.exp (-u l)) else 0) := by
    filter_upwards [hb] with u hu
    rw [kind_block, arr_block, coins_block,
      hinv _ _ _ hu hω (prior_block D q ω u (le_refl _))]
  rw [lintegral_congr_ae e]
  by_cases hk : kind D ω q = some i
  · simp only [hk, if_true]
    exact lint_coins (hΦ _)
  · simp [hk]
lemma transfer_coin (T : ℝ) (i : Fin n) {F : ℝ → RandomSeeds → State n} (hF : Predict D true F)
    (Ψ : State n → (ℕ → ℝ) → ℝ) (hΨ : ∀ s, Measurable (Ψ s)) (R : ℝ) (hR : ∀ s u, |Ψ s u| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
      (fun k ω => Ψ (F (arr D ω k) ω) (coinsOf k ω)))
      (fun p => D.arrivalRate i * ∫ v, Ψ (F p.1 p.2) v ∂uniformLaw) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have mΨ : Measurable (fun p : State n × (ℕ → ℝ) => Ψ p.1 p.2) :=
    measurable_from_prod_countable_right (fun a => hΨ a)
  have mc (k : ℕ) : Measurable (coinsOf k) := by
    refine measurable_pi_iff.mpr fun l => ?_
    unfold coinsOf; fun_prop
  have mF (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
    hF.meas.comp ((arr_meas D k).prodMk measurable_id)
  have hint (x : State n) : Integrable (Ψ x) uniformLaw :=
    Integrable.of_bound (hΨ x).aestronglyMeasurable R (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hR x u)
  let φ (s : Bool) (x : State n) : ℝ≥0∞ := ∫⁻ v, signed s (Ψ x v) ∂uniformLaw
  have hφ (s : Bool) : Predict D true (fun t ω => φ s (F t ω)) := by
    refine ⟨(Measurable.of_discrete (f := φ s)).comp hF.meas, ?_⟩
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [h t ω η hw he hp]⟩
  let G (t : ℝ) (ω : RandomSeeds) : Bool × State n := (if t ≤ T then true else false, F t ω)
  have hG : Predict D true G := by
    refine ⟨?_, ?_⟩
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
        measurable_const).prodMk hF.meas
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [G, h t ω η hw he hp]⟩
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2) _
    (fun k => mΨ.comp ((mF k).prodMk (mc k))) ⟨R, fun k ω => hR _ _⟩
    (fun s p => ENNReal.ofReal (D.arrivalRate i) * φ s (F p.1 p.2))
    (fun s => measurable_const.mul (hφ s).meas) ?_ ?_
  · intro s
    let Φ (b : Bool × State n) (u : ℕ → ℝ) : ℝ≥0∞ := if b.1 then signed s (Ψ b.2 u) else 0
    have hΦ (b : Bool × State n) : Measurable (Φ b) := by
      unfold Φ; split
      · cases s
        · exact (hΨ _).neg.ennreal_ofReal
        · exact (hΨ _).ennreal_ofReal
      · exact measurable_const
    have e1 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i ∧ arr D ω k ≤ T then signed s (Ψ (F (arr D ω k) ω) (coinsOf k ω)) else 0) =
          (if kind D ω k = some i then Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2]
    have e2 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i then ∫⁻ v, Φ (G (arr D ω k) ω) v ∂uniformLaw else 0) =
          (if kind D ω k = some i ∧ arr D ω k ≤ T then φ s (F (arr D ω k) ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2, φ]
    have mk (k : ℕ) : MeasurableSet {ω | kind D ω k = some i} :=
      measurableSet_eq_fun (kind_meas D k) measurable_const
    have mterm (k : ℕ) : Measurable (fun ω => if kind D ω k = some i then
        Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) :=
      Measurable.ite (mk k) ((measurable_from_prod_countable_right
        (f := fun p : (Bool × State n) × (ℕ → ℝ) => Φ p.1 p.2) (fun b => hΦ b)).comp
        ((hG.meas.comp ((arr_meas D k).prodMk measurable_id)).prodMk (mc k))) measurable_const
    simp only [e1]
    rw [lintegral_tsum (fun k => (mterm k).aemeasurable)]
    simp only [coin_factor hG Φ hΦ i, e2]
    have mterm2 (k : ℕ) : Measurable (fun ω => if kind D ω k = some i ∧ arr D ω k ≤ T then
        φ s (F (arr D ω k) ω) else 0) :=
      Measurable.ite ((mk k).inter (measurableSet_le (arr_meas D k) measurable_const))
        ((hφ s).meas.comp ((arr_meas D k).prodMk measurable_id)) measurable_const
    rw [← lintegral_tsum (fun k => (mterm2 k).aemeasurable),
      span_birth hn (hφ s) T i]
    exact (lintegral_const_mul _ ((hφ s).meas)).symm
  · filter_upwards with p
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive i).le, ← mul_sub]
    congr 1
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _)]
    simp [φ, signed]
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ}
def cls (n : ℕ) (u : ℝ) : Option (Fin (n + 1)) := if u < 1 / 2 then none else some (botLabel n u)
def coin (ω : RandomSeeds) (l : ℕ) : ℝ := Real.exp (-ω (l, 3))
def getC {n : ℕ} (y : CmpState m n) (i : Fin m) : Option (Fin (n + 1)) → ℕ
  | none => y.1 i
  | some s => y.2 i s
def incrC {n : ℕ} (y : CmpState m n) (i : Fin m) : Option (Fin (n + 1)) → CmpState m n
  | none => (Function.update y.1 i (y.1 i + 1), y.2)
  | some s => (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s + 1)))
def decrC {n : ℕ} (y : CmpState m n) (i : Fin m) : Option (Fin (n + 1)) → CmpState m n
  | none => (Function.update y.1 i (y.1 i - 1), y.2)
  | some s => (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s - 1)))
lemma le_incrC {n : ℕ} (y : CmpState m n) (i : Fin m) (c : Option (Fin (n + 1))) :
    y ≤ incrC y i c := by
  cases c with
  | none =>
    refine ⟨fun i' => ?_, le_rfl⟩
    by_cases h : i' = i
    · subst h; simp [incrC]
    · simp [incrC, Function.update_of_ne h]
  | some s =>
    refine ⟨le_rfl, fun i' s' => ?_⟩
    by_cases h : i' = i
    · subst h
      by_cases h2 : s' = s
      · subst h2; simp [incrC]
      · simp [incrC, Function.update_of_ne h2]
    · simp [incrC, Function.update_of_ne h]
lemma decrC_le {n : ℕ} (y : CmpState m n) (i : Fin m) (c : Option (Fin (n + 1))) :
    decrC y i c ≤ y := by
  cases c with
  | none =>
    refine ⟨fun i' => ?_, le_rfl⟩
    by_cases h : i' = i
    · subst h; simp [decrC]
    · simp [decrC, Function.update_of_ne h]
  | some s =>
    refine ⟨le_rfl, fun i' s' => ?_⟩
    by_cases h : i' = i
    · subst h
      by_cases h2 : s' = s
      · subst h2; simp [decrC]
      · simp [decrC, Function.update_of_ne h2]
    · simp [decrC, Function.update_of_ne h]
def cnt (M : Market m k) (n : ℕ) (ω : RandomSeeds) (S : Finset ℕ) (i : Fin m)
    (c : Option (Fin (n + 1))) : ℕ :=
  (S.filter fun l => kind M.toInstance ω l = some (Fin.castAdd k i) ∧ cls n (coin ω l) = c).card
def lab (M : Market m k) (n : ℕ) (ω : RandomSeeds) (S : Finset ℕ) : CmpState m n :=
  (fun i => cnt M n ω S i none, fun i s => cnt M n ω S i (some s))
lemma getC_lab (M : Market m k) (n : ℕ) (ω : RandomSeeds) (S : Finset ℕ) (i : Fin m)
    (c : Option (Fin (n + 1))) : getC (lab M n ω S) i c = cnt M n ω S i c := by
  cases c <;> rfl
lemma lab_ext {n : ℕ} {y z : CmpState m n} (h : ∀ i c, getC y i c = getC z i c) : y = z := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  have h1 : y1 = z1 := funext fun i => h i none
  have h2 : y2 = z2 := funext fun i => funext fun s => h i (some s)
  rw [h1, h2]
lemma getC_incrC {n : ℕ} (y : CmpState m n) (i i' : Fin m) (c c' : Option (Fin (n + 1))) :
    getC (incrC y i c) i' c' = if i' = i ∧ c' = c then getC y i' c' + 1 else getC y i' c' := by
  cases c with
  | none =>
    cases c' with
    | none =>
      by_cases h : i' = i
      · subst h; simp [incrC, getC]
      · simp [incrC, getC, Function.update_of_ne h, h]
    | some s' => simp [incrC, getC]
  | some s =>
    cases c' with
    | none => simp [incrC, getC]
    | some s' =>
      by_cases h : i' = i
      · subst h
        by_cases h2 : s' = s
        · subst h2; simp [incrC, getC]
        · simp [incrC, getC, Function.update_of_ne h2, h2]
      · simp [incrC, getC, Function.update_of_ne h, h]
lemma getC_decrC {n : ℕ} (y : CmpState m n) (i i' : Fin m) (c c' : Option (Fin (n + 1))) :
    getC (decrC y i c) i' c' = if i' = i ∧ c' = c then getC y i' c' - 1 else getC y i' c' := by
  cases c with
  | none =>
    cases c' with
    | none =>
      by_cases h : i' = i
      · subst h; simp [decrC, getC]
      · simp [decrC, getC, Function.update_of_ne h, h]
    | some s' => simp [decrC, getC]
  | some s =>
    cases c' with
    | none => simp [decrC, getC]
    | some s' =>
      by_cases h : i' = i
      · subst h
        by_cases h2 : s' = s
        · subst h2; simp [decrC, getC]
        · simp [decrC, getC, Function.update_of_ne h2, h2]
      · simp [decrC, getC, Function.update_of_ne h, h]
lemma lab_insert (M : Market m k) (n : ℕ) (ω : RandomSeeds) {S : Finset ℕ} {l : ℕ} (hl : l ∉ S)
    {i : Fin m} (hk : kind M.toInstance ω l = some (Fin.castAdd k i)) :
    lab M n ω (insert l S) = incrC (lab M n ω S) i (cls n (coin ω l)) := by
  apply lab_ext
  intro i' c'
  rw [getC_incrC, getC_lab, getC_lab]
  unfold cnt
  rw [Finset.filter_insert]
  by_cases h : i' = i ∧ c' = cls n (coin ω l)
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨hk, rfl⟩, if_pos ⟨rfl, rfl⟩, Finset.card_insert_of_notMem]
    intro hm; exact hl (Finset.mem_filter.mp hm).1
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    refine ⟨?_, h2.symm⟩
    rw [hk] at h1
    exact (Fin.castAdd_injective _ _ (Option.some.inj h1)).symm
lemma lab_insert_off (M : Market m k) (n : ℕ) (ω : RandomSeeds) {S : Finset ℕ} {l : ℕ}
    (hk : ∀ i : Fin m, kind M.toInstance ω l ≠ some (Fin.castAdd k i)) :
    lab M n ω (insert l S) = lab M n ω S := by
  apply lab_ext
  intro i' c'
  rw [getC_lab, getC_lab]
  unfold cnt
  rw [Finset.filter_insert, if_neg (fun h => hk i' h.1)]
lemma lab_congr (M : Market m k) (n : ℕ) (ω : RandomSeeds) {S S' : Finset ℕ}
    (h : ∀ l (i : Fin m), kind M.toInstance ω l = some (Fin.castAdd k i) → (l ∈ S ↔ l ∈ S')) :
    lab M n ω S = lab M n ω S' := by
  apply lab_ext
  intro i' c'
  rw [getC_lab, getC_lab]
  unfold cnt
  congr 1
  ext l
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h l i' h2).mp h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h l i' h2).mpr h1, h2, h3⟩
lemma lab_erase (M : Market m k) (n : ℕ) (ω : RandomSeeds) {S : Finset ℕ} {l : ℕ} (hl : l ∈ S)
    {i : Fin m} (hk : kind M.toInstance ω l = some (Fin.castAdd k i)) :
    lab M n ω (S.erase l) = decrC (lab M n ω S) i (cls n (coin ω l)) := by
  have he := lab_insert M n ω (Finset.notMem_erase l S) hk
  rw [Finset.insert_erase hl] at he
  apply lab_ext
  intro i' c'
  rw [he, getC_decrC, getC_incrC]
  split_ifs <;> omega
lemma lab_erase_off (M : Market m k) (n : ℕ) (ω : RandomSeeds) {S : Finset ℕ} {l : ℕ}
    (hk : ∀ i : Fin m, kind M.toInstance ω l ≠ some (Fin.castAdd k i)) :
    lab M n ω (S.erase l) = lab M n ω S := by
  apply lab_congr
  intro l' i h
  rw [Finset.mem_erase]
  constructor
  · exact fun h' => h'.2
  · intro h'
    refine ⟨?_, h'⟩
    rintro rfl
    exact hk i h
lemma cls_none_iff (n : ℕ) (u : ℝ) : cls n u = none ↔ u < 1 / 2 := by
  unfold cls; split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by simp), fun h' => absurd h' h⟩
lemma cls_some (n : ℕ) (s : Fin (n + 1)) {u : ℝ}
    (h1 : 1 / 2 + (s : ℝ) / (2 * ((n : ℝ) + 1)) ≤ u)
    (h2 : u < 1 / 2 + ((s : ℝ) + 1) / (2 * ((n : ℝ) + 1))) : cls n u = some s := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hu : ¬ u < 1 / 2 := by
    intro h
    have : (0 : ℝ) ≤ (s : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  unfold cls
  rw [if_neg hu]
  congr 1
  apply Fin.ext
  simp only [botLabel]
  have e1 : (s : ℝ) ≤ (2 * u - 1) * ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_right (sub_le_sub_right h1 (1 / 2)) (by positivity :
      (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
    have e : (1 / 2 + (s : ℝ) / (2 * ((n : ℝ) + 1)) - 1 / 2) * (2 * ((n : ℝ) + 1)) = s := by
      field_simp; ring
    nlinarith
  have e2 : (2 * u - 1) * ((n : ℝ) + 1) < (s : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_right (sub_lt_sub_right h2 (1 / 2)) (by positivity :
      (0 : ℝ) < 2 * ((n : ℝ) + 1))
    have e : (1 / 2 + ((s : ℝ) + 1) / (2 * ((n : ℝ) + 1)) - 1 / 2) * (2 * ((n : ℝ) + 1)) =
        (s : ℝ) + 1 := by
      field_simp; ring
    nlinarith
  have hf : ⌊(2 * u - 1) * ((n : ℝ) + 1)⌋₊ = (s : ℕ) := by
    rw [Nat.floor_eq_iff (hs.trans e1)]
    exact ⟨e1, e2⟩
  rw [hf]
  exact min_eq_right (Nat.lt_succ_iff.mp s.isLt)
lemma measurable_botLabel_val (n : ℕ) : Measurable (fun u : ℝ => ((botLabel n u : Fin (n + 1)) : ℕ)) := by
  simp only [botLabel]
  exact Measurable.of_discrete.comp
    ((measurable_const.mul measurable_id |>.sub measurable_const).mul measurable_const).nat_floor
lemma measurableSet_cls (n : ℕ) (c : Option (Fin (n + 1))) : MeasurableSet {u : ℝ | cls n u = c} := by
  cases c with
  | none =>
    have : {u : ℝ | cls n u = none} = Iio (1 / 2) := by ext u; simp [cls_none_iff]
    rw [this]; exact measurableSet_Iio
  | some s =>
    have : {u : ℝ | cls n u = some s} =
        Ici (1 / 2) ∩ ((fun u : ℝ => ((botLabel n u : Fin (n + 1)) : ℕ)) ⁻¹' {(s : ℕ)}) := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
        Set.mem_singleton_iff, cls]
      split_ifs with h
      · simp only [reduceCtorEq, false_iff, not_and, not_le]; intro h'; linarith
      · simp only [Option.some.injEq, not_lt.mp h, true_and]
        exact ⟨fun e => by rw [e], fun e => Fin.ext e⟩
    rw [this]
    exact measurableSet_Ici.inter ((measurable_botLabel_val n) (measurableSet_singleton _))
def unif01 : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
instance unif01_prob : IsProbabilityMeasure unif01 := ⟨by simp [unif01]⟩
lemma unif_cls_none (n : ℕ) : (1 : ℝ) / 2 ≤ unif01.real {u : ℝ | cls n u = none} := by
  have hsub : Ico (0 : ℝ) (1 / 2) ⊆ {u : ℝ | cls n u = none} ∩ Icc 0 1 := by
    intro u hu
    refine ⟨(cls_none_iff n u).mpr hu.2, hu.1, by linarith [hu.2]⟩
  have : unif01.real {u : ℝ | cls n u = none} = volume.real ({u : ℝ | cls n u = none} ∩ Icc 0 1) := by
    simp only [unif01, measureReal_def, Measure.restrict_apply (measurableSet_cls n none)]
  rw [this]
  have h := measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_right
    (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤))
  rw [Real.volume_real_Ico_of_le (by norm_num)] at h
  linarith
lemma unif_cls_some (n : ℕ) (s : Fin (n + 1)) :
    (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ unif01.real {u : ℝ | cls n u = some s} := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a := 1 / 2 + (s : ℝ) / (2 * ((n : ℝ) + 1)) with ha
  set b := 1 / 2 + ((s : ℝ) + 1) / (2 * ((n : ℝ) + 1)) with hb
  have hs1 : (s : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := s.isLt; have : (s : ℕ) ≤ n := Nat.lt_succ_iff.mp this
    have : (s : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have ha0 : 0 ≤ a := by positivity
  have hb1 : b ≤ 1 := by
    have : ((s : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hb]; linarith
  have hab : b - a = 1 / (2 * ((n : ℝ) + 1)) := by
    simp only [a, b]; field_simp; ring
  have hsub : Ico a b ⊆ {u : ℝ | cls n u = some s} ∩ Icc 0 1 := by
    intro u hu
    exact ⟨cls_some n s hu.1 hu.2, ha0.trans hu.1, hu.2.le.trans hb1⟩
  have : unif01.real {u : ℝ | cls n u = some s} =
      volume.real ({u : ℝ | cls n u = some s} ∩ Icc 0 1) := by
    simp only [unif01, measureReal_def, Measure.restrict_apply (measurableSet_cls n (some s))]
  rw [this]
  have h := measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_right
    (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤))
  rw [Real.volume_real_Ico_of_le (by linarith [hab, show (0:ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity])] at h
  linarith
lemma uniform_eval0 : uniformLaw.map (fun v : ℕ → ℝ => v 0) = unif01 := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  unfold uniformLaw unif01
  exact Measure.infinitePi_map_eval _ 0
lemma birth_int (n : ℕ) (g : Option (Fin (n + 1)) → ℝ) (hg : ∀ c, 0 ≤ g c) :
    g none / 2 + ∑ s : Fin (n + 1), g (some s) / (2 * ((n : ℝ) + 1)) ≤
      ∫ v, g (cls n (v 0)) ∂uniformLaw := by
  have mc : Measurable (fun u : ℝ => g (cls n u)) := by
    have : (fun u : ℝ => g (cls n u)) = fun u => ∑ c : Option (Fin (n + 1)),
        Set.indicator {u | cls n u = c} (fun _ => g c) u := by
      funext u
      rw [Finset.sum_eq_single (cls n u)]
      · simp
      · intro c _ hc; simp [Set.indicator, Ne.symm hc]
      · simp
    rw [this]
    exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (measurableSet_cls n c)
  have e1 : (∫ v, g (cls n (v 0)) ∂uniformLaw) = ∫ u, g (cls n u) ∂unif01 := by
    rw [← uniform_eval0, integral_map (measurable_pi_apply 0).aemeasurable mc.aestronglyMeasurable]
  rw [e1]
  have e2 : (fun u : ℝ => g (cls n u)) = fun u => ∑ c : Option (Fin (n + 1)),
      Set.indicator {u | cls n u = c} (fun _ => g c) u := by
    funext u
    rw [Finset.sum_eq_single (cls n u)]
    · simp
    · intro c _ hc; simp [Set.indicator, Ne.symm hc]
    · simp
  rw [e2, integral_finset_sum _ (fun c _ => (integrable_const (g c)).indicator (measurableSet_cls n c))]
  simp only [integral_indicator_const _ (measurableSet_cls n _), smul_eq_mul]
  rw [Fintype.sum_option]
  apply add_le_add
  · have := unif_cls_none n
    have := hg none
    nlinarith
  · apply Finset.sum_le_sum
    intro s _
    have hs := unif_cls_some n s
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hs (hg _)
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ}
def dlt {n : ℕ} (W : CmpState m n → ℝ) (y : CmpState m n) (i : Fin m) (c : Option (Fin (n + 1))) : ℝ :=
  W (decrC y i c) - W y
def TE {n : ℕ} (E : Fin m → Fin k → Prop) (y : CmpState m n) (j : Fin k) : Prop := ∀ i, E i j → y.1 i = 0
def avail {n : ℕ} (E : Fin m → Fin k → Prop) (y : CmpState m n) (j : Fin k) : Prop :=
  ∃ i, E i j ∧ (0 < y.1 i ∨ ∃ s, 0 < y.2 i s)
def hJ {n : ℕ} (E : Fin m → Fin k → Prop) (r : Fin k → ℝ) (W : CmpState m n → ℝ)
    (y : CmpState m n) (j : Fin k) : ℝ :=
  r j * (if avail E y j then 1 else 0) +
    (if TE E y j then ∑ i, ∑ s, (if E i j ∧ 0 < y.2 i s then dlt W y i (some s) else 0)
     else ∑ i, (if E i j then (if 0 < y.1 i then (1:ℝ) else 0) * dlt W y i none else 0))
lemma dlt_nonpos {N : ℕ} (W : CmpState m N → ℝ) (hW : Monotone W) (y : CmpState m N) (i : Fin m)
    (c : Option (Fin (N + 1))) : dlt W y i c ≤ 0 :=
  sub_nonpos.mpr (hW (decrC_le y i c))
def birthPart (M : Market m k) {n : ℕ} (W : CmpState m n → ℝ) (y : CmpState m n) : ℝ :=
  ∑ i, M.offRate i * ∫ v, (W (incrC y i (cls n (v 0))) - W y) ∂uniformLaw
def deathPart (M : Market m k) {n : ℕ} (W : CmpState m n → ℝ) (y : CmpState m n) : ℝ :=
  ∑ i, ∑ c : Option (Fin (n + 1)), M.patience i * (getC y i c : ℝ) * dlt W y i c
lemma birth_ge (M : Market m k) {n : ℕ} (W : CmpState m n → ℝ) (hW : Monotone W) (y : CmpState m n) :
    ∑ i, (M.offRate i / 2 * (W (Function.update y.1 i (y.1 i + 1), y.2) - W y) +
      ∑ s : Fin (n + 1), M.offRate i / (2 * ((n : ℝ) + 1)) *
        (W (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s + 1))) - W y)) ≤
    birthPart M W y := by
  unfold birthPart
  apply Finset.sum_le_sum
  intro i _
  have h := birth_int n (fun c => W (incrC y i c) - W y)
    (fun c => sub_nonneg.mpr (hW (le_incrC y i c)))
  have hl := (M.offRate_pos i).le
  have := mul_le_mul_of_nonneg_left h hl
  refine le_trans (le_of_eq ?_) this
  simp only [incrC]
  rw [mul_add (M.offRate i), Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro s _; ring
lemma gen_cmp (M : Market m k) {n : ℕ} (E : Fin m → Fin k → Prop) (r : Fin k → ℝ)
    (W : CmpState m n → ℝ) (hW : Monotone W) (y : CmpState m n) :
    cmpGen M.offRate M.patience M.onRate E n W y + cmpAvail (fun j => M.onRate j * r j) E y ≤
      birthPart M W y + deathPart M W y + ∑ j, M.onRate j * hJ E r W y j := by
  have hb := birth_ge M W hW y
  set γ := M.onRate
  have hY (j : Fin k) : TE E y j →
      (∑ i, (if E i j then (if 0 < y.1 i then (1:ℝ) else 0) * dlt W y i none else 0)) = 0 := by
    intro h
    apply Finset.sum_eq_zero
    intro i _
    by_cases he : E i j
    · rw [if_pos he, h i he]; simp
    · rw [if_neg he]
  have hsplit (j : Fin k) : hJ E r W y j = r j * (if avail E y j then 1 else 0) +
      (∑ i, (if E i j then (if 0 < y.1 i then (1:ℝ) else 0) * dlt W y i none else 0)) +
      cmpTE E y.1 j * ∑ i, ∑ s, (if E i j ∧ 0 < y.2 i s then dlt W y i (some s) else 0) := by
    unfold hJ cmpTE
    by_cases h : TE E y j
    · have h' : ∀ i, E i j → y.1 i = 0 := h
      rw [if_pos h, if_pos h', hY j h]; ring
    · have h' : ¬ ∀ i, E i j → y.1 i = 0 := h
      rw [if_neg h, if_neg h']; ring
  have honline : ∑ j, γ j * hJ E r W y j =
      cmpAvail (fun j => γ j * r j) E y +
      ∑ i, cmpGamma γ E i * (if 0 < y.1 i then (1:ℝ) else 0) * dlt W y i none +
      ∑ i, ∑ s, (if 0 < y.2 i s then cmpDepl γ E y.1 i else 0) * dlt W y i (some s) := by
    simp only [hsplit, mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    · unfold cmpAvail avail; apply Finset.sum_congr rfl; intro j _; ring
    · unfold cmpGamma
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    · unfold cmpDepl
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      split_ifs with hpos
      · rw [Finset.sum_mul, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases he : E i j
        · simp [he, hpos]; ring
        · simp [he]
      · rw [zero_mul]
        apply Finset.sum_eq_zero; intro j _
        have : ¬ (E i j ∧ 0 < y.2 i s) := fun h => hpos h.2
        simp [this]
  have hdeath : deathPart M W y = ∑ i, (M.patience i * (y.1 i : ℝ) * dlt W y i none +
      ∑ s, M.patience i * (y.2 i s : ℝ) * dlt W y i (some s)) := by
    unfold deathPart
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_option]; rfl
  rw [honline, hdeath]
  unfold cmpGen
  have e : ∀ i, (y.1 i : ℝ) * (M.patience i + cmpGamma γ E i) *
      (W (Function.update y.1 i (y.1 i - 1), y.2) - W y) =
      M.patience i * (y.1 i : ℝ) * dlt W y i none + cmpGamma γ E i * (y.1 i : ℝ) * dlt W y i none := by
    intro i; simp only [dlt, decrC, γ]; ring
  have e2 : ∀ i s, ((y.2 i s : ℝ) * M.patience i + (if 0 < y.2 i s then cmpDepl γ E y.1 i else 0)) *
      (W (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s - 1))) - W y) =
      M.patience i * (y.2 i s : ℝ) * dlt W y i (some s) +
        (if 0 < y.2 i s then cmpDepl γ E y.1 i else 0) * dlt W y i (some s) := by
    intro i s; simp only [dlt, decrC, γ]; ring
  have hcmp : ∑ i, cmpGamma γ E i * (y.1 i : ℝ) * dlt W y i none ≤
      ∑ i, cmpGamma γ E i * (if 0 < y.1 i then (1:ℝ) else 0) * dlt W y i none := by
    apply Finset.sum_le_sum
    intro i _
    have hg : 0 ≤ cmpGamma γ E i := Finset.sum_nonneg fun j _ => (M.onRate_pos j).le
    have hd := dlt_nonpos W hW y i none
    have hgd : cmpGamma γ E i * dlt W y i none ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg hd
    have hind : (if 0 < y.1 i then (1:ℝ) else 0) ≤ (y.1 i : ℝ) := by
      split_ifs with h
      · exact_mod_cast h
      · exact Nat.cast_nonneg _
    nlinarith
  simp only [e, e2, Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at hb
  linarith
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {t T : ℝ} {π : MatchingPolicy}
lemma shock_split (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (f : Finset ℕ → ℝ) :
    ∑ t ∈ history D π ω T, (f (nowPool D π ω t) - f (livePool D π ω t)) =
      ∑ k ∈ born D T ω, (f (insert k (livePool D π ω (arr D ω k))) - f (livePool D π ω (arr D ω k))) +
      ∑ k ∈ born D T ω, (if dep D ω k ≤ T then
        (if arr D ω k < dep D ω k then
          f ((livePool D π ω (dep D ω k)).erase k) - f (livePool D π ω (dep D ω k)) else 0) else 0) := by
  set Yb : ℕ → ℝ := fun k => f (insert k (livePool D π ω (arr D ω k))) - f (livePool D π ω (arr D ω k))
  set Yd : ℕ → ℝ := fun k => if arr D ω k < dep D ω k then
    f ((livePool D π ω (dep D ω k)).erase k) - f (livePool D π ω (dep D ω k)) else 0
  have hstep (t : ℝ) (ht : t ≤ T) :
      f (nowPool D π ω t) - f (livePool D π ω t) = pulse D ω T (arr D ω) Yb t + pulse D ω T (dep D ω) Yd t := by
    by_cases ha : ∃ k, arr D ω k = t
    · obtain ⟨k, rfl⟩ := ha
      rw [pulse_one h.strict.injective _ (h.mem_born.mpr ht)]
      have hd : pulse D ω T (dep D ω) Yd (arr D ω k) = 0 := by
        by_cases e : ∃ m, dep D ω m = arr D ω k
        · obtain ⟨m, hm⟩ := e
          have eq : m = k := by_contra fun h' => h.dep_arr _ _ h' hm
          subst m
          rw [← hm, pulse_dep h _ (hm.le.trans ht)]
          simp [Yd, hm]
        exact pulse_none _ _ _ _ e
      rw [hd, add_zero, pool_birth h hf]
    simp only [pulse_none D ω Yb T ha, zero_add]
    by_cases hd : ∃ k, dep D ω k = t
    · obtain ⟨k, rfl⟩ := hd
      rw [pulse_dep h Yd ht]
      have hk : arr D ω k < dep D ω k := (dep_ge D h.pos k).lt_of_ne (fun e => ha ⟨k, e⟩)
      rw [pool_depart h π hk]
      simp [Yd, hk]
    have he : ¬event D ω t := not_or.mpr ⟨ha, hd⟩
    rw [pulse_none D ω Yd T hd, pool_none h π he]; simp
  rw [Finset.sum_congr rfl fun t ht => hstep t ((hist_mem h hf hT).mp ht).2.1,
    Finset.sum_add_distrib, pulse_sum h hf hT _ (fun k => ⟨h.birth k, .inl ⟨k, rfl⟩⟩),
    pulse_sum h hf hT _ (fun k => ⟨(h.birth k).trans_le (dep_ge D h.pos k), .inr ⟨k, rfl⟩⟩)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [Yb, h.mem_born.mp hk]
variable {m k : ℕ}
lemma post_lab (M : Market m k) (N : ℕ) {π : MatchingPolicy} (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance π ω) (ht : 0 ≤ t) :
    lab M N ω (postPool M.toInstance π ω t) =
      lab M N ω (Fire.left (nowPool M.toInstance π ω t) (actNow M.toInstance π ω t)) := by
  apply lab_congr
  intro l i hk
  rw [← available_eq, Fire.live_left hw hf ht, hw.postPool, Fire.cutoff_lt hw]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨ht, h1, _, hk, .inl h2⟩, h3⟩
  · rintro ⟨h1, ⟨_, _, i', hk', hd⟩, h3⟩
    have hi' : i' = Fin.castAdd k i := Option.some.inj (hk'.symm.trans hk)
    subst hi'
    exact ⟨h1, hd.resolve_right (fun h => life_off M i h.1), h3⟩
lemma left_empty (A : Finset ℕ) : Fire.left A ∅ = A := by
  unfold Fire.left; exact Finset.filter_true_of_mem (fun x _ => by simp [Fire.free])
lemma lab_left_one (M : Market m k) (N : ℕ) (A : Finset ℕ) {l q : ℕ} {j : Fin k}
    (hq : kind M.toInstance ω q = some (Fin.natAdd m j)) :
    lab M N ω (Fire.left A {(l, q)}) = lab M N ω (A.erase l) := by
  apply lab_congr
  intro x i hk
  simp only [Fire.left, Fire.free, Finset.mem_filter, Finset.mem_singleton, forall_eq,
    Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hx, h1, _⟩; exact ⟨fun h => h1 h.symm, hx⟩
  · rintro ⟨h1, hx⟩
    refine ⟨hx, fun h => h1 h.symm, fun h => ?_⟩
    subst h; rw [hq] at hk; exact off_ne_on i j (Option.some.inj hk).symm
lemma cnt_pos (M : Market m k) (N : ℕ) (S : Finset ℕ) (i : Fin m) (c : Option (Fin (N + 1)))
    (h : 0 < cnt M N ω S i c) :
    ∃ l ∈ S, kind M.toInstance ω l = some (Fin.castAdd k i) ∧ cls N (coin ω l) = c := by
  obtain ⟨l, hl⟩ := Finset.card_pos.mp h
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hl
  exact ⟨l, h1, h2, h3⟩
lemma sum_le_of_nonpos {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s, f x ≤ 0) {a : ι}
    (ha : a ∈ s) : ∑ x ∈ s, f x ≤ f a := by
  have := Finset.single_le_sum (f := fun x => -f x) (fun x hx => by linarith [hf x hx]) ha
  simp only [Finset.sum_neg_distrib] at this
  linarith
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω : RandomSeeds}
section greedy
variable (M : Market m k) (N : ℕ) (E : Fin m → Fin k → Prop) (j : Fin k) (L : List (ℕ × Fin m))
  (u : ℕ → ℝ) (S : Finset ℕ)
  (hL : ∀ l i, (l, i) ∈ L ↔ l ∈ S ∧ kind M.toInstance ω l = some (Fin.castAdd k i))
  (hu : ∀ r : Fin L.length, u r = coin ω (L.get r).1)
include hL hu
lemma top_exists (h : ∃ i, E i j ∧ 0 < (lab M N ω S).1 i) :
    ∃ r : Fin L.length, E (L.get r).2 j ∧ u r < 1 / 2 := by
  obtain ⟨i, hE, hp⟩ := h
  obtain ⟨l, hlS, hk, hc⟩ := cnt_pos M N S i none hp
  have hmem : (l, i) ∈ L := (hL l i).mpr ⟨hlS, hk⟩
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  refine ⟨r, by rw [hr]; exact hE, ?_⟩
  rw [hu r, hr]
  exact (cls_none_iff N _).mp hc
lemma bot_exists {i : Fin m} {s : Fin (N + 1)} (hE : E i j) (hp : 0 < (lab M N ω S).2 i s) :
    ∃ r : Fin L.length, E (L.get r).2 j ∧ 1 / 2 ≤ u r := by
  obtain ⟨l, hlS, hk, hc⟩ := cnt_pos M N S i (some s) hp
  have hmem : (l, i) ∈ L := (hL l i).mpr ⟨hlS, hk⟩
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  refine ⟨r, by rw [hr]; exact hE, ?_⟩
  rw [hu r, hr]
  by_contra hlt
  push Not at hlt
  rw [(cls_none_iff N _).mpr hlt] at hc
  exact absurd hc (by simp)
lemma greedy_none (h : greedyTopBot E j L u = none) : ¬ avail E (lab M N ω S) j := by
  unfold greedyTopBot at h
  split at h
  · exact absurd h (by simp)
  rename_i h1
  rw [Option.map_eq_none_iff] at h
  rw [List.find?_eq_none] at h1 h
  rintro ⟨i, hE, hp | ⟨s, hs⟩⟩
  · obtain ⟨r, hr1, hr2⟩ := top_exists M N E j L u S hL hu ⟨i, hE, hp⟩
    exact h1 r (List.mem_finRange r) (by simp only [decide_eq_true_eq]; exact ⟨hr1, hr2⟩)
  · obtain ⟨r, hr1, hr2⟩ := bot_exists M N E j L u S hL hu hE hs
    exact h r (List.mem_finRange r) (by simp only [decide_eq_true_eq]; exact ⟨hr1, hr2⟩)
lemma greedy_some {l : ℕ} (h : greedyTopBot E j L u = some l) :
    ∃ i, (l, i) ∈ L ∧ E i j ∧
      (coin ω l < 1 / 2 ∨ (1 / 2 ≤ coin ω l ∧ TE E (lab M N ω S) j)) := by
  unfold greedyTopBot at h
  split at h
  · rename_i r hr
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    obtain rfl := Option.some.inj h
    refine ⟨(L.get r).2, List.get_mem L r, hp.1, .inl ?_⟩
    rw [← hu r]; exact hp.2
  · rename_i h1
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    rw [List.find?_eq_none] at h1
    refine ⟨(L.get r).2, List.get_mem L r, hp.1, .inr ⟨by rw [← hu r]; exact hp.2, ?_⟩⟩
    intro i hE
    by_contra hne
    obtain ⟨r', hr1, hr2⟩ := top_exists M N E j L u S hL hu ⟨i, hE, Nat.pos_of_ne_zero hne⟩
    exact h1 r' (List.mem_finRange r') (by simp only [decide_eq_true_eq]; exact ⟨hr1, hr2⟩)
end greedy
lemma hJ_none {N : ℕ} (E : Fin m → Fin k → Prop) (r : Fin k → ℝ) (W : CmpState m N → ℝ)
    (y : CmpState m N) (j : Fin k) (h : ¬ avail E y j) : hJ E r W y j = 0 := by
  have hTE : TE E y j := by
    intro i hE
    by_contra hne
    exact h ⟨i, hE, .inl (Nat.pos_of_ne_zero hne)⟩
  unfold hJ
  rw [if_neg h, if_pos hTE, mul_zero, zero_add]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro s _
  rw [if_neg]
  rintro ⟨hE, hs⟩
  exact h ⟨i, hE, .inr ⟨s, hs⟩⟩
lemma hJ_some {N : ℕ} (E : Fin m → Fin k → Prop) (r : Fin k → ℝ) (W : CmpState m N → ℝ)
    (hW : Monotone W) (y : CmpState m N) (j : Fin k) (i : Fin m) (c : Option (Fin (N + 1)))
    (hE : E i j) (hc : 0 < getC y i c) (hcase : c = none ∨ TE E y j) :
    hJ E r W y j ≤ r j + dlt W y i c := by
  have hav : avail E y j := by
    cases c with
    | none => exact ⟨i, hE, .inl hc⟩
    | some s => exact ⟨i, hE, .inr ⟨s, hc⟩⟩
  unfold hJ
  rw [if_pos hav, mul_one]
  apply add_le_add_right
  cases c with
  | none =>
    have hTE : ¬ TE E y j := fun h => by
      have := h i hE; simp only [getC] at hc; omega
    rw [if_neg hTE]
    refine (sum_le_of_nonpos _ _ (fun i' _ => ?_) (Finset.mem_univ i)).trans ?_
    · split_ifs
      · rw [one_mul]; exact dlt_nonpos W hW y i' none
      · rw [zero_mul]
      · exact le_rfl
    · have h1 : 0 < y.1 i := by simp only [getC] at hc; exact hc
      rw [if_pos hE, if_pos h1, one_mul]
  | some s =>
    have hTE : TE E y j := hcase.resolve_left (by simp)
    rw [if_pos hTE]
    have hin : ∀ i', ∑ s', (if E i' j ∧ 0 < y.2 i' s' then dlt W y i' (some s') else 0) ≤ 0 :=
      fun i' => Finset.sum_nonpos fun s' _ => by split_ifs <;> [exact dlt_nonpos W hW y i' _; exact le_rfl]
    refine (sum_le_of_nonpos _ _ (fun i' _ => hin i') (Finset.mem_univ i)).trans ?_
    refine (sum_le_of_nonpos _ _ (fun s' _ => ?_) (Finset.mem_univ s)).trans ?_
    · split_ifs <;> [exact dlt_nonpos W hW y i _; exact le_rfl]
    · rw [if_pos ⟨hE, hc⟩]
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω : RandomSeeds} {T : ℝ}
section
variable (M : Market m k) (N : ℕ) (E : Fin m → Fin k → Prop) (r : Fin k → ℝ) (W : CmpState m N → ℝ)
lemma kind_ne_off {q : ℕ} {j : Fin k} (hq : kind M.toInstance ω q = some (Fin.natAdd m j)) :
    ∀ i : Fin m, kind M.toInstance ω q ≠ some (Fin.castAdd k i) :=
  fun i h => off_ne_on i j (Option.some.inj (h.symm.trans hq))
lemma online_step (hW : Monotone W) (hrE : ∀ i j, E i j → r j ≤ M.reward i j)
    (hw : Path M.toInstance ω) (hf : feasiblePath M.toInstance (rulePolicy M (greedyTopBot E)) ω)
    {q : ℕ} {j : Fin k} (hq : M.onlineTypeOf ω q = some j) :
    hJ E r W (lab M N ω (livePool M.toInstance (rulePolicy M (greedyTopBot E)) ω
        (arr M.toInstance ω q))) j ≤
      (∑ e ∈ actNow M.toInstance (rulePolicy M (greedyTopBot E)) ω (arr M.toInstance ω q),
          pairReward M.toInstance ω e) +
        W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω (arr M.toInstance ω q))) -
        W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω (arr M.toInstance ω q))) := by
  set D := M.toInstance
  set R := greedyTopBot (m := m) (k := k) E
  set π := rulePolicy M R
  set S := livePool D π ω (arr D ω q)
  have hq' := (onType_iff M ω q j).mp hq
  have hnow : nowPool D π ω (arr D ω q) = insert q S := pool_birth hw hf q
  have hlabnow : lab M N ω (nowPool D π ω (arr D ω q)) = lab M N ω S := by
    rw [hnow]; exact lab_insert_off M N ω (kind_ne_off M hq')
  set L := ruleAvail M R ω q
  have hL : ∀ l i, (l, i) ∈ L ↔ l ∈ S ∧ kind D ω l = some (Fin.castAdd k i) := by
    intro l i
    rw [← mem_avB M R hw hq l i, ← List.mem_toFinset, available_eq, hnow, Finset.mem_insert]
    constructor
    · rintro ⟨hl | hl, hk⟩
      · subst hl; exact absurd hk (kind_ne_off M hq' i)
      · exact ⟨hl, hk⟩
    · rintro ⟨hl, hk⟩; exact ⟨.inr hl, hk⟩
  have hu : ∀ r : Fin L.length, ruleCoins M R ω q r = coin ω (L.get r).1 := by
    intro r
    unfold ruleCoins coin
    rw [dif_pos r.isLt]
    rfl
  have hact := act_online M R hw hf hq
  have ht0 : (0 : ℝ) ≤ arr D ω q := (hw.birth q).le
  rw [post_lab M N hw hf ht0, hlabnow]
  rcases hR : R j L (ruleCoins M R ω q) with _ | l
  · rw [hR] at hact
    simp only at hact
    rw [hact, left_empty, hlabnow, Finset.sum_empty,
      hJ_none E r W _ j (greedy_none M N E j L _ S hL hu hR)]
    simp
  · rw [hR] at hact
    obtain ⟨i, hmem, hE, hcase⟩ := greedy_some M N E j L _ S hL hu hR
    have hl : l ∈ L.map Prod.fst := List.mem_map.mpr ⟨(l, i), hmem, rfl⟩
    simp only at hact
    rw [if_pos hl] at hact
    obtain ⟨hlS, hk⟩ := (hL l i).mp hmem
    rw [hact, lab_left_one M N _ hq', Finset.sum_singleton, reward_pair M hk hq', hnow,
      Finset.erase_insert_of_ne (fun (h : q = l) => kind_ne_off M hq' i (by rw [h]; exact hk)),
      lab_insert_off M N ω (kind_ne_off M hq'), lab_erase M N ω hlS hk]
    have hc : 0 < getC (lab M N ω S) i (cls N (coin ω l)) := by
      rw [getC_lab]
      exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hlS, hk, rfl⟩⟩
    have hcase' : cls N (coin ω l) = none ∨ TE E (lab M N ω S) j := by
      rcases hcase with h | h
      · exact .inl ((cls_none_iff N _).mpr h)
      · exact .inr h.2
    have := hJ_some E r W hW (lab M N ω S) j i _ hE hc hcase'
    have := hrE i j hE
    unfold dlt at *
    linarith
lemma hist_bound (hW : Monotone W) (hrE : ∀ i j, E i j → r j ≤ M.reward i j)
    (hw : Path M.toInstance ω) (hf : feasiblePath M.toInstance (rulePolicy M (greedyTopBot E)) ω)
    (hT : 0 ≤ T) :
    ∑ j, tally M.toInstance T
      (fun k ω => kind M.toInstance ω k = some (Fin.natAdd m j) ∧ arr M.toInstance ω k ≤ T)
      (fun k ω => hJ E r W (lab M N ω (livePool M.toInstance (rulePolicy M (greedyTopBot E)) ω
        (arr M.toInstance ω k))) j) ω ≤
    ∑ t ∈ history M.toInstance (rulePolicy M (greedyTopBot E)) ω T,
      ((∑ e ∈ actNow M.toInstance (rulePolicy M (greedyTopBot E)) ω t, pairReward M.toInstance ω e)
        + W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))
        - W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) := by
  set D := M.toInstance
  set π := rulePolicy M (greedyTopBot (m := m) (k := k) E)
  let Bt (t : ℝ) := (∑ e ∈ actNow D π ω t, pairReward D ω e) + W (lab M N ω (postPool D π ω t))
    - W (lab M N ω (nowPool D π ω t))
  let g (q : ℕ) : ℝ := match M.onlineTypeOf ω q with
    | some j => hJ E r W (lab M N ω (livePool D π ω (arr D ω q))) j
    | none => 0
  let S := (born D T ω).filter (fun q => M.onlineTypeOf ω q ≠ none)
  have hrhs : (∑ j, tally D T (fun k ω => kind D ω k = some (Fin.natAdd m j) ∧ arr D ω k ≤ T)
      (fun k ω => hJ E r W (lab M N ω (livePool D π ω (arr D ω k))) j) ω) =
      ∑ q ∈ born D T ω, g q := by
    unfold tally
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    have hle := hw.mem_born.mp hq
    simp only [g]
    cases ho : M.onlineTypeOf ω q with
    | none =>
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hk, _⟩
      rw [(onType_iff M ω q j).mpr hk] at ho
      cases ho
    | some j0 =>
      have e (j : Fin k) : (kind D ω q = some (Fin.natAdd m j) ∧ arr D ω q ≤ T) ↔ j0 = j := by
        rw [← onType_iff M ω q j, ho]
        simp [hle]
      simp only [e]
      rw [Finset.sum_ite_eq]
      simp
  rw [hrhs]
  have hsub : S.image (arr D ω) ⊆ history D π ω T := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    unfold history
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1))
  rw [← Finset.sum_subset hsub (f := Bt) ?_]
  · rw [Finset.sum_image (fun a _ b _ h => hw.strict.injective h)]
    rw [← Finset.sum_subset (Finset.filter_subset (fun q => M.onlineTypeOf ω q ≠ none) (born D T ω)) (f := g) ?_]
    · apply Finset.sum_le_sum
      intro q hq
      have ho := (Finset.mem_filter.mp hq).2
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp ho
      simp only [Bt, g, hj]
      exact online_step M N E r W hW hrE hw hf hj
    · intro q _ hq
      simp only [S, Finset.mem_filter, not_and, not_not] at hq
      simp only [g]
      rw [hq (by assumption)]
  · intro t ht hnot
    have hm := (hist_mem hw hf hT).mp ht
    have ha := act_empty M (greedyTopBot E) hw hf hm.1.le (by
      intro q hq e
      apply hnot
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hw.mem_born.mpr (e ▸ hm.2.1), hq⟩, e⟩)
    simp only [Bt]
    rw [post_lab M N hw hf hm.1.le, ha, left_empty, Finset.sum_empty]
    ring
lemma balance (hw : Path M.toInstance ω) (hf : feasiblePath M.toInstance (rulePolicy M (greedyTopBot E)) ω)
    (hT : 0 ≤ T) :
    paid M.toInstance (rulePolicy M (greedyTopBot E)) T ω +
      W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω T)) - W (lab M N ω ∅) =
    ∑ t ∈ history M.toInstance (rulePolicy M (greedyTopBot E)) ω T,
      ((∑ e ∈ actNow M.toInstance (rulePolicy M (greedyTopBot E)) ω t, pairReward M.toInstance ω e)
        + W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))
        - W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) +
    ∑ t ∈ history M.toInstance (rulePolicy M (greedyTopBot E)) ω T,
      (W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t)) -
        W (lab M N ω (livePool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) := by
  have he := telescope hw hf hT (fun S => W (lab M N ω S))
  rw [paid_split hw hf hT, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun t _ => show
    ((∑ e ∈ actNow M.toInstance (rulePolicy M (greedyTopBot E)) ω t, pairReward M.toInstance ω e)
        + W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))
        - W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) +
      (W (lab M N ω (nowPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t)) -
        W (lab M N ω (livePool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) =
    (∑ e ∈ actNow M.toInstance (rulePolicy M (greedyTopBot E)) ω t, pairReward M.toInstance ω e) +
      (W (lab M N ω (postPool M.toInstance (rulePolicy M (greedyTopBot E)) ω t)) -
        W (lab M N ω (livePool M.toInstance (rulePolicy M (greedyTopBot E)) ω t))) by ring),
    Finset.sum_add_distrib, he]
  ring
end
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω η : RandomSeeds} {t T : ℝ}
lemma transfer_coinG {n : ℕ} {D : Instance n} {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [DiscreteMeasurableSpace α]
    (T : ℝ) (i : Fin n) {F : ℝ → RandomSeeds → α} (hF : Predict D true F)
    (Ψ : α → (ℕ → ℝ) → ℝ) (hΨ : ∀ s, Measurable (Ψ s)) (R : ℝ) (hR : ∀ s u, |Ψ s u| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
      (fun k ω => Ψ (F (arr D ω k) ω) (coinsOf k ω)))
      (fun p => D.arrivalRate i * ∫ v, Ψ (F p.1 p.2) v ∂uniformLaw) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have mΨ : Measurable (fun p : α × (ℕ → ℝ) => Ψ p.1 p.2) :=
    measurable_from_prod_countable_right (fun a => hΨ a)
  have mc (k : ℕ) : Measurable (coinsOf k) := by
    refine measurable_pi_iff.mpr fun l => ?_
    unfold coinsOf; fun_prop
  have mF (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
    hF.meas.comp ((arr_meas D k).prodMk measurable_id)
  have hint (x : α) : Integrable (Ψ x) uniformLaw :=
    Integrable.of_bound (hΨ x).aestronglyMeasurable R (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hR x u)
  let φ (s : Bool) (x : α) : ℝ≥0∞ := ∫⁻ v, signed s (Ψ x v) ∂uniformLaw
  have hφ (s : Bool) : Predict D true (fun t ω => φ s (F t ω)) := by
    refine ⟨(Measurable.of_discrete (f := φ s)).comp hF.meas, ?_⟩
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [h t ω η hw he hp]⟩
  let G (t : ℝ) (ω : RandomSeeds) : Bool × α := (if t ≤ T then true else false, F t ω)
  have hG : Predict D true G := by
    refine ⟨?_, ?_⟩
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
        measurable_const).prodMk hF.meas
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [G, h t ω η hw he hp]⟩
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2) _
    (fun k => mΨ.comp ((mF k).prodMk (mc k))) ⟨R, fun k ω => hR _ _⟩
    (fun s p => ENNReal.ofReal (D.arrivalRate i) * φ s (F p.1 p.2))
    (fun s => measurable_const.mul (hφ s).meas) ?_ ?_
  · intro s
    let Φ (b : Bool × α) (u : ℕ → ℝ) : ℝ≥0∞ := if b.1 then signed s (Ψ b.2 u) else 0
    have hΦ (b : Bool × α) : Measurable (Φ b) := by
      unfold Φ; split
      · cases s
        · exact (hΨ _).neg.ennreal_ofReal
        · exact (hΨ _).ennreal_ofReal
      · exact measurable_const
    have e1 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i ∧ arr D ω k ≤ T then signed s (Ψ (F (arr D ω k) ω) (coinsOf k ω)) else 0) =
          (if kind D ω k = some i then Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2]
    have e2 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i then ∫⁻ v, Φ (G (arr D ω k) ω) v ∂uniformLaw else 0) =
          (if kind D ω k = some i ∧ arr D ω k ≤ T then φ s (F (arr D ω k) ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2, φ]
    have mk (k : ℕ) : MeasurableSet {ω | kind D ω k = some i} :=
      measurableSet_eq_fun (kind_meas D k) measurable_const
    have mterm (k : ℕ) : Measurable (fun ω => if kind D ω k = some i then
        Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) :=
      Measurable.ite (mk k) ((measurable_from_prod_countable_right
        (f := fun p : (Bool × α) × (ℕ → ℝ) => Φ p.1 p.2) (fun b => hΦ b)).comp
        ((hG.meas.comp ((arr_meas D k).prodMk measurable_id)).prodMk (mc k))) measurable_const
    simp only [e1]
    rw [lintegral_tsum (fun k => (mterm k).aemeasurable)]
    simp only [coin_factor hG Φ hΦ i, e2]
    have mterm2 (k : ℕ) : Measurable (fun ω => if kind D ω k = some i ∧ arr D ω k ≤ T then
        φ s (F (arr D ω k) ω) else 0) :=
      Measurable.ite ((mk k).inter (measurableSet_le (arr_meas D k) measurable_const))
        ((hφ s).meas.comp ((arr_meas D k).prodMk measurable_id)) measurable_const
    rw [← lintegral_tsum (fun k => (mterm2 k).aemeasurable),
      span_birth hn (hφ s) T i]
    exact (lintegral_const_mul _ ((hφ s).meas)).symm
  · filter_upwards with p
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive i).le, ← mul_sub]
    congr 1
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _)]
    simp [φ, signed]
section
variable (M : Market m k) (N : ℕ) (π : MatchingPolicy)
def Qc (i : Fin m) (c : Option (Fin (N + 1))) : ℕ → ℝ → RandomSeeds → Prop :=
  fun l t ω => Live M.toInstance π (Fin.castAdd k i) t ω l ∧ cls N (coin ω l) = c
def Fst (t : ℝ) (ω : RandomSeeds) : CmpState m N :=
  (fun i => ⌊(census (Qc M N π i none) t ω).toReal⌋₊,
   fun i s => ⌊(census (Qc M N π i (some s)) t ω).toReal⌋₊)
lemma census_card (hw : Path M.toInstance ω) (i : Fin m) (c : Option (Fin (N + 1))) (t : ℝ) :
    census (Qc M N π i c) t ω = (cnt M N ω (livePool M.toInstance π ω t) i c : ℝ≥0∞) := by
  unfold census
  rw [tsum_eq_sum (s := born M.toInstance t ω) (fun l hl =>
    if_neg (fun (e : Qc M N π i c l t ω) => hl (hw.mem_born.mpr e.1.2.1.le))), ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold cnt
  congr 2
  ext l
  rw [Finset.mem_filter, Finset.mem_filter, hw.livePool, hw.mem_born]
  unfold Qc Live
  constructor
  · rintro ⟨_, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨⟨h2, h3, h4⟩, h1, h5⟩
  · rintro ⟨⟨h2, h3, h4⟩, h1, h5⟩; exact ⟨h2.le, ⟨h1, h2, h3, h4⟩, h5⟩
lemma census_real (hw : Path M.toInstance ω) (i : Fin m) (c : Option (Fin (N + 1))) (t : ℝ) :
    (census (Qc M N π i c) t ω).toReal = (getC (Fst M N π t ω) i c : ℝ) := by
  cases c <;> simp [getC, Fst, census_card M N π hw]
lemma Fst_eq (hw : Path M.toInstance ω) (t : ℝ) :
    Fst M N π t ω = lab M N ω (livePool M.toInstance π ω t) := by
  apply lab_ext
  intro i c
  rw [getC_lab]
  have := census_real M N π hw i c t
  rw [census_card M N π hw] at this
  simp only [ENNReal.toReal_natCast, Nat.cast_inj] at this
  exact this.symm
lemma meas_coin (l : ℕ) : Measurable (fun ω : RandomSeeds => coin ω l) := by
  unfold coin; fun_prop
lemma Q_meas (hadm : admissible M.toInstance π) (i : Fin m) (c : Option (Fin (N + 1))) (l : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Qc M N π i c l p.1 p.2} :=
  (live_meas hadm (Fin.castAdd k i) l).inter
    ((meas_coin l).comp measurable_snd (measurableSet_cls N c))
lemma Q_iff (hp : Prior M.toInstance true t ω η)
    (hπ : ∀ e, Earlier π ω t e ↔ Earlier π η t e) (i : Fin m) (c : Option (Fin (N + 1))) (l : ℕ) :
    Qc M N π i c l t ω ↔ Qc M N π i c l t η := by
  have hL := hp.live hπ (Fin.castAdd k i) l
  unfold Qc
  constructor
  · rintro ⟨h1, h2⟩
    have hc := hp.coins l 0 (.inr h1.2.1)
    simp only [zero_add] at hc
    exact ⟨hL.mp h1, by unfold coin at h2 ⊢; rw [← hc]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := hL.mpr h1
    have hc := hp.coins l 0 (.inr h1'.2.1)
    simp only [zero_add] at hc
    exact ⟨h1', by unfold coin at h2 ⊢; rw [hc]; exact h2⟩
lemma Q_predict (hadm : admissible M.toInstance π) (ha : Adapt M.toInstance true π)
    (i : Fin m) (c : Option (Fin (N + 1))) (l : ℕ) :
    Predict M.toInstance true (fun t ω => if Qc M N π i c l t ω then (1 : ℝ≥0∞) else 0) := by
  constructor
  · exact Measurable.ite (Q_meas M N π hadm i c l) measurable_const measurable_const
  obtain ⟨S, hS, hπ⟩ := ha
  refine ⟨S, hS, fun t ω η hw he hp => ?_⟩
  simp only [Q_iff M N π hp (hπ t ω η hw he hp) i c l]
lemma Fst_predict (hadm : admissible M.toInstance π) (ha : Adapt M.toInstance true π) :
    Predict M.toInstance true (Fst M N π) := by
  have hc (i : Fin m) (c : Option (Fin (N + 1))) := census_pred (Q_predict M N π hadm ha i c)
  constructor
  · unfold Fst
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i => (hc i none).meas.ennreal_toReal.nat_floor
    · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun s =>
        (hc i (some s)).meas.ennreal_toReal.nat_floor
  obtain ⟨S, hS, hπ⟩ := ha
  refine ⟨S, hS, fun t ω η hw he hp => ?_⟩
  have e (i : Fin m) (c : Option (Fin (N + 1))) : census (Qc M N π i c) t ω = census (Qc M N π i c) t η := by
    unfold census
    apply tsum_congr; intro l
    simp only [Q_iff M N π hp (hπ t ω η hw he hp) i c l]
  unfold Fst
  simp only [e]
end
section
variable (M : Market m k) (N : ℕ) (W : CmpState m N → ℝ) (π : MatchingPolicy)
def Psi (i : Fin m) (y : CmpState m N) (v : ℕ → ℝ) : ℝ := W (incrC y i (cls N (v 0))) - W y
lemma coins0 (l : ℕ) (ω : RandomSeeds) : coinsOf l ω 0 = coin ω l := by
  simp [coinsOf, coin]
lemma births_eq (hw : Path M.toInstance ω) (hf : feasiblePath M.toInstance π ω) :
    ∑ l ∈ born M.toInstance T ω, (W (lab M N ω (insert l (livePool M.toInstance π ω (arr M.toInstance ω l)))) -
      W (lab M N ω (livePool M.toInstance π ω (arr M.toInstance ω l)))) =
    ∑ i, tally M.toInstance T
      (fun l ω => kind M.toInstance ω l = some (Fin.castAdd k i) ∧ arr M.toInstance ω l ≤ T)
      (fun l ω => Psi N W i (Fst M N π (arr M.toInstance ω l) ω) (coinsOf l ω)) ω := by
  unfold tally
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hle := hw.mem_born.mp hl
  by_cases hoff : ∃ i, kind M.toInstance ω l = some (Fin.castAdd k i)
  · obtain ⟨i0, hi0⟩ := hoff
    rw [Finset.sum_eq_single i0]
    · unfold Psi
      rw [if_pos ⟨hi0, hle⟩]
      simp only []
      rw [Fst_eq M N π hw, coins0,
        lab_insert M N ω (pool_miss hw π l) hi0]
    · intro i _ hne
      rw [if_neg]
      rintro ⟨h1, _⟩
      rw [hi0] at h1
      exact hne (Fin.castAdd_injective _ _ (Option.some.inj h1)).symm
    · simp
  · push Not at hoff
    rw [lab_insert_off M N ω hoff, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hoff i h1
lemma deaths_eq (hw : Path M.toInstance ω) :
    ∑ l ∈ born M.toInstance T ω, (if dep M.toInstance ω l ≤ T then
        (if arr M.toInstance ω l < dep M.toInstance ω l then
          W (lab M N ω ((livePool M.toInstance π ω (dep M.toInstance ω l)).erase l)) -
            W (lab M N ω (livePool M.toInstance π ω (dep M.toInstance ω l))) else 0) else 0) =
    ∑ i, ∑ c : Option (Fin (N + 1)), tally M.toInstance T
      (fun l ω => Qc M N π i c l (dep M.toInstance ω l) ω ∧ dep M.toInstance ω l ≤ T)
      (fun l ω => dlt W (Fst M N π (dep M.toInstance ω l) ω) i c) ω := by
  unfold tally
  simp only [Finset.sum_comm (s := Finset.univ (α := Option (Fin (N + 1)))) (t := born M.toInstance T ω)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have hQ (i : Fin m) (c : Option (Fin (N + 1))) :
      Qc M N π i c l (dep M.toInstance ω l) ω ↔
        kind M.toInstance ω l = some (Fin.castAdd k i) ∧
          l ∈ livePool M.toInstance π ω (dep M.toInstance ω l) ∧ cls N (coin ω l) = c := by
    unfold Qc Live
    rw [hw.livePool]
    tauto
  by_cases hd : dep M.toInstance ω l ≤ T
  swap
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro c _
    rw [if_neg (fun h => hd h.2)]
  rw [if_pos hd]
  by_cases hlive : l ∈ livePool M.toInstance π ω (dep M.toInstance ω l)
  · have hlt := ((hw.livePool _ _ _).mp hlive).1
    rw [if_pos hlt]
    by_cases hoff : ∃ i, kind M.toInstance ω l = some (Fin.castAdd k i)
    · obtain ⟨i0, hi0⟩ := hoff
      rw [Finset.sum_eq_single i0, Finset.sum_eq_single (cls N (coin ω l))]
      · rw [if_pos ⟨(hQ i0 _).mpr ⟨hi0, hlive, rfl⟩, hd⟩, Fst_eq M N π hw,
          lab_erase M N ω hlive hi0, dlt]
      · intro c _ hc
        rw [if_neg]
        rintro ⟨h, _⟩
        exact hc ((hQ i0 c).mp h).2.2.symm
      · simp
      · intro i _ hne
        apply Finset.sum_eq_zero; intro c _
        rw [if_neg]
        rintro ⟨h, _⟩
        have h1 := ((hQ i c).mp h).1
        rw [hi0] at h1
        exact hne (Fin.castAdd_injective _ _ (Option.some.inj h1)).symm
      · simp
    · push Not at hoff
      rw [lab_erase_off M N ω hoff, sub_self]
      symm
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hoff i ((hQ i c).mp h).1
  · rw [Finset.erase_eq_of_notMem hlive, sub_self]
    have : (if arr M.toInstance ω l < dep M.toInstance ω l then (0:ℝ) else 0) = 0 := by simp
    rw [this]
    symm
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro c _
    rw [if_neg]
    rintro ⟨h, _⟩
    exact hlive ((hQ i c).mp h).2.1
end
end
end BGD
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace BGD
open DynCore DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ}
lemma zeroAvgB (D : Instance 0) (π : MatchingPolicy) : averageReward D π = 0 := by
  have emp (ω : RandomSeeds) (i) : arrivalType D.toMarkedPoissonData ω i = none := by
    cases arrivalType D.toMarkedPoissonData ω i with
    | none => rfl
    | some i => exact Fin.elim0 i
  simp [averageReward, expectedReward, accumulatedRewardPart, pairReward, emp, liminf_const]
def gBits (E : Fin m → Fin k → Prop) (j : Fin k) (L : List (ℕ × Fin m)) (b : Fin L.length → Bool) :
    Option ℕ :=
  match (List.finRange L.length).find? (fun r => decide (E (L.get r).2 j ∧ b r = true)) with
  | some r => some (L.get r).1
  | none =>
    ((List.finRange L.length).find? (fun r => decide (E (L.get r).2 j ∧ b r = false))).map
      (fun r => (L.get r).1)
lemma greedy_bits (E : Fin m → Fin k → Prop) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) :
    greedyTopBot E j L u = gBits E j L (fun r => decide (u r < 1 / 2)) := by
  unfold greedyTopBot gBits
  have e1 : (fun r : Fin L.length => decide (E (L.get r).2 j ∧ u r < 1 / 2)) =
      (fun r => decide (E (L.get r).2 j ∧ decide (u r < 1 / 2) = true)) := by
    funext r; simp
  have e2 : (fun r : Fin L.length => decide (E (L.get r).2 j ∧ 1 / 2 ≤ u r)) =
      (fun r => decide (E (L.get r).2 j ∧ decide (u r < 1 / 2) = false)) := by
    funext r; simp
  rw [e1, e2]
  rfl
lemma greedy_meas (E : Fin m → Fin k → Prop) (j : Fin k) (L : List (ℕ × Fin m)) (o : Option ℕ) :
    MeasurableSet {u : ℕ → ℝ | greedyTopBot E j L u = o} := by
  have hm : Measurable (fun u : ℕ → ℝ => fun r : Fin L.length => decide (u r < 1 / 2)) := by
    refine measurable_pi_iff.mpr fun r => measurable_to_bool ?_
    have : (fun u : ℕ → ℝ => decide (u r < 1 / 2)) ⁻¹' {true} = {u | u r < 1 / 2} := by
      ext u; simp
    rw [this]
    exact measurableSet_lt (measurable_pi_apply _) measurable_const
  have : {u : ℕ → ℝ | greedyTopBot E j L u = o} =
      (fun u : ℕ → ℝ => fun r : Fin L.length => decide (u r < 1 / 2)) ⁻¹'
        {b | gBits E j L b = o} := by
    ext u; simp [greedy_bits]
  rw [this]
  exact hm (MeasurableSet.of_discrete)
lemma arate_off (M : Market m k) (i : Fin m) :
    M.toInstance.arrivalRate (Fin.castAdd k i) = M.offRate i := by
  simp [Market.toInstance, Market.allRates]
lemma mu_off (M : Market m k) (i : Fin m) : μ M.toInstance (Fin.castAdd k i) = M.patience i := by
  show finiteDeathRate (M.toInstance.lifetime (Fin.castAdd k i)) = _
  simp [Market.toInstance, Market.lifetimes, finiteDeathRate]
lemma rate_onB (M : Market m k) (j : Fin k) :
    M.toInstance.arrivalRate (Fin.natAdd m j) = M.onRate j := by
  simp [Market.toInstance, Market.allRates]
lemma hJ_bound {N : ℕ} (E : Fin m → Fin k → Prop) (r : Fin k → ℝ) (W : CmpState m N → ℝ) {C : ℝ}
    (hWb : ∀ y, |W y| ≤ C) (y : CmpState m N) (j : Fin k) :
    |hJ E r W y j| ≤ |r j| + (∑ i : Fin m, ∑ s : Fin (N + 1), 2 * C + ∑ i : Fin m, 2 * C) := by
  have hd (i : Fin m) (c : Option (Fin (N + 1))) : |dlt W y i c| ≤ 2 * C := by
    unfold dlt
    have h1 := abs_le.mp (hWb (decrC y i c)); have h2 := abs_le.mp (hWb y)
    rw [abs_le]; constructor <;> linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hWb y)
  unfold hJ
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have : |(if avail E y j then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    nlinarith [abs_nonneg (r j)]
  · split_ifs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by linarith))
      apply Finset.sum_le_sum; intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro s _
      split_ifs
      · exact hd i _
      · rw [abs_zero]; linarith
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by linarith))
      apply Finset.sum_le_sum; intro i _
      split_ifs
      · rw [one_mul]; exact hd i none
      · rw [zero_mul, abs_zero]; linarith
      · rw [abs_zero]; linarith
lemma Psi_bound {N : ℕ} (W : CmpState m N → ℝ) {C : ℝ} (hWb : ∀ y, |W y| ≤ C) (i : Fin m)
    (y : CmpState m N) (v : ℕ → ℝ) : |Psi N W i y v| ≤ 2 * C := by
  unfold Psi
  have h1 := abs_le.mp (hWb (incrC y i (cls N (v 0)))); have h2 := abs_le.mp (hWb y)
  rw [abs_le]; constructor <;> linarith
lemma Psi_meas {N : ℕ} (W : CmpState m N → ℝ) (i : Fin m) (y : CmpState m N) :
    Measurable (Psi N W i y) := by
  unfold Psi
  have : (fun v : ℕ → ℝ => W (incrC y i (cls N (v 0))) - W y) = fun v => ∑ c : Option (Fin (N + 1)),
      Set.indicator {v : ℕ → ℝ | cls N (v 0) = c} (fun _ => W (incrC y i c) - W y) v := by
    funext v
    rw [Finset.sum_eq_single (cls N (v 0))]
    · simp
    · intro c _ hc; simp [Set.indicator, Ne.symm hc]
    · simp
  rw [this]
  exact Finset.measurable_sum _ fun c _ => measurable_const.indicator
    (show MeasurableSet ((fun f : ℕ → ℝ => f 0) ⁻¹' {u | cls N u = c}) from
      measurable_pi_apply 0 (measurableSet_cls N c))
theorem bgd_eta (M : Market m k) (E : Fin m → Fin k → Prop) (r : Fin k → ℝ)
    (hrE : ∀ i j, E i j → r j ≤ M.reward i j) (n : ℕ)
    (W : CmpState m n → ℝ) (C c η : ℝ) (hW : Monotone W) (hWb : ∀ y, |W y| ≤ C)
    (hG : ∀ y, c - η - cmpAvail (fun j => M.onRate j * r j) E y ≤
      cmpGen M.offRate M.patience M.onRate E n W y) (hn : 0 < m + k) :
    ((c - η : ℝ) : EReal) ≤ M.gain (rulePolicy M (greedyTopBot E)) := by
  set D := M.toInstance
  set π := rulePolicy M (greedyTopBot (m := m) (k := k) E)
  have hadm : admissible D π := rule_policy_admissible M _ (greedy_meas E)
  have ha : Adapt D true π := rule_adapt M _ hn
  have hC : 0 ≤ C := (abs_nonneg _).trans (hWb 0)
  set F := Fst M n π
  have hF : Predict D true F := Fst_predict M n π hadm ha
  unfold Market.gain
  apply lower_avg hn hadm (c := 2 * C)
  intro T hT
  have trB := Transfer.sum fun i : Fin m =>
    transfer_coinG T (Fin.castAdd k i) hF (Psi n W i) (Psi_meas W i) (2 * C) (Psi_bound W hWb i)
  have trD := Transfer.sum fun i : Fin m => Transfer.sum fun c : Option (Fin (n + 1)) =>
    transfer_death (Q := Qc M n π i c) T (Fin.castAdd k i)
      (F := fun t ω => dlt W (F t ω) i c) (hF.comp (fun y => dlt W y i c))
      ⟨2 * C, fun t ω => by
        unfold dlt
        have h1 := abs_le.mp (hWb (decrC (F t ω) i c)); have h2 := abs_le.mp (hWb (F t ω))
        rw [abs_le]; constructor <;> linarith⟩
      (Q_predict M n π hadm ha i c) (fun l t ω hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩)
  have trO := Transfer.sum fun j : Fin k =>
    transfer_birth T (Fin.natAdd m j) (F := fun t ω => hJ E r W (F t ω) j)
      (hF.comp (fun y => hJ E r W y j)) ⟨_, fun t ω => hJ_bound E r W hWb (F t ω) j⟩
  have tr := (trB.add trD).add trO
  calc (c - η) * T = ∫ _ : Point, (c - η) ∂span T := (span_const _ hT.le).symm
    _ ≤ _ := by
      refine integral_mono_ae (integrable_const _) tr.rhs ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hp
      change Path D p.2 at hp
      have hg := gen_cmp M E r W hW (F p.1 p.2)
      have hc := hG (F p.1 p.2)
      have e1 : (∑ i : Fin m, D.arrivalRate (Fin.castAdd k i) *
          ∫ v, Psi n W i (F p.1 p.2) v ∂uniformLaw) = birthPart M W (F p.1 p.2) := by
        unfold birthPart Psi
        apply Finset.sum_congr rfl; intro i _
        rw [arate_off]
      have e2 : (∑ i : Fin m, ∑ c : Option (Fin (n + 1)), μ D (Fin.castAdd k i) *
          (census (Qc M n π i c) p.1 p.2).toReal * dlt W (F p.1 p.2) i c) = deathPart M W (F p.1 p.2) := by
        unfold deathPart
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro c _
        rw [mu_off, census_real M n π hp]
      have e3 : (∑ j : Fin k, D.arrivalRate (Fin.natAdd m j) * hJ E r W (F p.1 p.2) j) =
          ∑ j, M.onRate j * hJ E r W (F p.1 p.2) j := by
        apply Finset.sum_congr rfl; intro j _
        rw [rate_onB]
      rw [e1, e2, e3]
      linarith
    _ = _ := tr.eq.symm
    _ ≤ ∫ ω, (paid D π T ω + 2 * C) ∂seedLaw := by
      refine integral_mono_ae tr.lhs ((integr_paid hn hadm hT.le).add (integrable_const _)) ?_
      filter_upwards [path_ae D hn, hadm.2.2] with ω hw hf
      have hb := balance M n E W hw hf hT.le
      have hs := shock_split hw hf hT.le (fun S => W (lab M n ω S))
      have hh := hist_bound M n E r W hW hrE hw hf hT.le
      have hbe := births_eq (T := T) M n W π hw hf
      have hde := deaths_eq (T := T) M n W π hw
      have hon : (∑ j, tally D T (fun k ω => kind D ω k = some (Fin.natAdd m j) ∧ arr D ω k ≤ T)
          (fun k ω => hJ E r W (F (arr D ω k) ω) j) ω) =
          ∑ j, tally D T (fun k ω => kind D ω k = some (Fin.natAdd m j) ∧ arr D ω k ≤ T)
          (fun k ω => hJ E r W (lab M n ω (livePool D π ω (arr D ω k))) j) ω := by
        unfold tally
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        simp only [F, Fst_eq M n π hw]
        rfl
      have h1 := abs_le.mp (hWb (lab M n ω (postPool D π ω T)))
      have h2 := abs_le.mp (hWb (lab M n ω ∅))
      rw [hon, ← hbe, ← hde]
      linarith
    _ = (∫ ω, paid D π T ω ∂seedLaw) + 2 * C := by
      rw [integral_add (integr_paid hn hadm hT.le) (integrable_const _)]
      simp
theorem bgd_main {m k : ℕ} (M : Market m k) (E : Fin m → Fin k → Prop) (r : Fin k → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hrE : ∀ i j, E i j → r j ≤ M.reward i j) (n : ℕ)
    (W : CmpState m n → ℝ) (C c η : ℝ) (hW : Monotone W) (hWb : ∀ y, |W y| ≤ C)
    (hG : ∀ y, c - η - cmpAvail (fun j => M.onRate j * r j) E y ≤
      cmpGen M.offRate M.patience M.onRate E n W y) :
    ((c - η : ℝ) : EReal) ≤ M.gain (rulePolicy M (greedyTopBot E)) := by
  rcases Nat.eq_zero_or_pos (m + k) with hn | hn
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    have h := hG (fun i => Fin.elim0 i, fun i => Fin.elim0 i)
    simp only [cmpAvail, cmpGen, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    unfold Market.gain
    rw [zeroAvgB M.toInstance]
    exact_mod_cast h
  · exact bgd_eta M E r hrE n W C c η hW hWb hG hn
end
end BGD
end
end

open MeasureTheory ProbabilityTheory StationaryBipMatching DynStochMatching.Reward
open scoped ENNReal NNReal
theorem solution {m k : ℕ} (M : Market m k) (E : Fin m → Fin k → Prop) (r : Fin k → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hrE : ∀ i j, E i j → r j ≤ M.reward i j) (n : ℕ)
    (W : CmpState m n → ℝ) (C c η : ℝ) (hW : Monotone W) (hWb : ∀ y, |W y| ≤ C)
    (hG : ∀ y, c - η - cmpAvail (fun j => M.onRate j * r j) E y ≤
      cmpGen M.offRate M.patience M.onRate E n W y) :
    ((c - η : ℝ) : EReal) ≤ M.gain (rulePolicy M (greedyTopBot E)) :=
  BGD.bgd_main M E r hr0 hrE n W C c η hW hWb hG
