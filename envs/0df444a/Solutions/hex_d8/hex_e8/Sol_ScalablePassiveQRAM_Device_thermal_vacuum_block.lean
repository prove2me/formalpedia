-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_vacuum_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:00:29.779519+00:00
-- url     : https://prove2.me/submissions/ff8a050c-67dc-40a6-bf98-b8d7832aa512

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance MVsolDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance MVsolDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem BR_ket_apply {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

def BRel {n : ℕ} (q : Qubit n) (o i : Bool) : Op (Basis n) :=
  fun y c => if (∀ r, r ≠ q → y r = c r) ∧ y q = o ∧ c q = i then 1 else 0

theorem BR_onQubit_outer {n : ℕ} (q : Qubit n) (o i : Bool) [inst : DecidableEq Bool] :
    onQubit q (outer (@ket Bool inst o) (@ket Bool inst i)) = BRel q o i := by
  ext y c
  unfold onQubit outer BRel
  simp only [BR_ket_apply]
  split_ifs <;> simp_all

theorem BR_raising {n : ℕ} (q : Qubit n) : raising q = BRel q true false := by
  unfold raising; exact BR_onQubit_outer q true false

theorem BR_lowering {n : ℕ} (q : Qubit n) : lowering q = BRel q false true := by
  unfold lowering; rw [BR_raising]
  ext y c
  simp only [Matrix.conjTranspose_apply, BRel]
  have : ((∀ r, r ≠ q → c r = y r) ∧ c q = true ∧ y q = false) ↔
      ((∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
  by_cases h : (∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true
  · rw [if_pos (this.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; simp

def BRgm {n : ℕ} (g : List (Qubit n × Bool × Bool)) : Op (Basis n) :=
  (g.map fun e => BRel e.1 e.2.1 e.2.2).prod

def BRcond {n : ℕ} (g : List (Qubit n × Bool × Bool)) (y c : Basis n) : Prop :=
  (∀ r, r ∉ g.map Prod.fst → y r = c r) ∧ ∀ e ∈ g, y e.1 = e.2.1 ∧ c e.1 = e.2.2

theorem BRgm_apply {n : ℕ} (g : List (Qubit n × Bool × Bool)) (hg : (g.map Prod.fst).Nodup)
    (y c : Basis n) : BRgm g y c = if BRcond g y c then 1 else 0 := by
  induction g generalizing y with
  | nil =>
    simp only [BRgm, List.map_nil, List.prod_nil, Matrix.one_apply, BRcond, List.not_mem_nil,
      not_false_eq_true, forall_const, false_imp_iff, implies_true, and_true]
    have : (y = c) ↔ ∀ r, y r = c r := funext_iff
    by_cases h : y = c
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  | cons e g ih =>
    rw [List.map_cons, List.nodup_cons] at hg
    obtain ⟨hq, hg⟩ := hg
    have hrw : BRgm (e :: g) = BRel e.1 e.2.1 e.2.2 * BRgm g := by
      simp [BRgm, List.map_cons, List.prod_cons]
    rw [hrw, Matrix.mul_apply]
    set z0 : Basis n := Function.update y e.1 e.2.2 with hz0
    rw [Finset.sum_eq_single z0]
    · rw [ih hg z0]
      have hz0q : z0 e.1 = e.2.2 := by simp [hz0]
      have hz0r : ∀ r, r ≠ e.1 → z0 r = y r := fun r hr => by simp [hz0, hr]
      have hiff : (y e.1 = e.2.1 ∧ BRcond g z0 c) ↔ BRcond (e :: g) y c := by
        unfold BRcond
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun r hr => ?_, ?_⟩
          · simp only [List.map_cons, List.mem_cons, not_or] at hr
            rw [← hz0r r hr.1]; exact h2 r hr.2
          · intro e' he'
            rcases List.mem_cons.1 he' with rfl | he'
            · refine ⟨h1, ?_⟩
              have := h2 e'.1 hq; rw [hz0q] at this; exact this.symm
            · have hne : e'.1 ≠ e.1 := by
                intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
              rw [← hz0r _ hne]; exact h3 e' he'
        · rintro ⟨h2, h3⟩
          refine ⟨(h3 e (List.mem_cons_self)).1, fun r hr => ?_, fun e' he' => ?_⟩
          · by_cases hre : r = e.1
            · subst hre; rw [hz0q]; exact (h3 e (List.mem_cons_self)).2.symm
            · rw [hz0r r hre]; apply h2
              simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hre, hr⟩
          · have hne : e'.1 ≠ e.1 := by
              intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
            rw [hz0r _ hne]; exact h3 e' (List.mem_cons_of_mem _ he')
      have hel : BRel e.1 e.2.1 e.2.2 y z0 = if y e.1 = e.2.1 then 1 else 0 := by
        unfold BRel
        by_cases h : y e.1 = e.2.1
        · rw [if_pos ⟨fun r hr => (hz0r r hr).symm, h, hz0q⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.2.1), if_neg h]
      rw [hel]
      by_cases h1 : y e.1 = e.2.1
      · by_cases h2 : BRcond g z0 c
        · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]; simp
        · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 (hiff.2 h').2)]; simp
      · rw [if_neg h1, if_neg (fun h' => h1 (hiff.2 h').1)]; simp
    · intro z _ hz
      have : BRel e.1 e.2.1 e.2.2 y z = 0 := by
        unfold BRel
        rw [if_neg]
        rintro ⟨h1, _, h3⟩
        apply hz; funext r
        by_cases hr : r = e.1
        · subst hr; simp [hz0, h3]
        · rw [← h1 r hr]; simp [hz0, hr]
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h



def BRLoc {n : ℕ} (S : Finset (Qubit n)) (M : Op (Basis n)) : Prop :=
  (∀ y c, M y c ≠ 0 → ∀ r ∉ S, y r = c r) ∧
  (∀ y c y' c', (∀ r ∈ S, y r = y' r) → (∀ r ∈ S, c r = c' r) → (∀ r ∉ S, y r = c r) →
    (∀ r ∉ S, y' r = c' r) → M y c = M y' c')

theorem BRLoc.transplant {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (h : BRLoc S M)
    {y c y' c' : Basis n} (hy : ∀ r ∈ S, y r = y' r) (hc : ∀ r ∈ S, c r = c' r)
    (hoff : ∀ r ∉ S, (y r = c r ↔ y' r = c' r)) : M y c = M y' c' := by
  by_cases ha : ∀ r ∉ S, y r = c r
  · exact h.2 y c y' c' hy hc ha (fun r hr => (hoff r hr).1 (ha r hr))
  · push Not at ha
    obtain ⟨r, hr, hne⟩ := ha
    have h1 : M y c = 0 := by
      by_contra h0; exact hne (h.1 y c h0 r hr)
    have h2 : M y' c' = 0 := by
      by_contra h0; exact hne ((hoff r hr).2 (h.1 y' c' h0 r hr))
    rw [h1, h2]

theorem BRLoc_add {n : ℕ} {S : Finset (Qubit n)} {M N : Op (Basis n)} (hM : BRLoc S M)
    (hN : BRLoc S N) : BRLoc S (M + N) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · by_contra hne
    apply h
    have a : M y c = 0 := by by_contra h0; exact hne (hM.1 y c h0 r hr)
    have b : N y c = 0 := by by_contra h0; exact hne (hN.1 y c h0 r hr)
    simp [a, b]
  · simp only [Matrix.add_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4, hN.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_zero {n : ℕ} (S : Finset (Qubit n)) : BRLoc S (0 : Op (Basis n)) :=
  ⟨fun y c h => absurd rfl h, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem BRLoc_smul {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (a : ℂ) (hM : BRLoc S M) :
    BRLoc S (a • M) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · apply hM.1 y c _ r hr; intro h0; apply h; simp [h0]
  · simp only [Matrix.smul_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_ct {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (hM : BRLoc S M) :
    BRLoc S M.conjTranspose := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · simp only [Matrix.conjTranspose_apply] at h
    exact (hM.1 c y (fun h0 => h (by simp [h0])) r hr).symm
  · simp only [Matrix.conjTranspose_apply]
    rw [hM.2 c y c' y' h2 h1 (fun r hr => (h3 r hr).symm) (fun r hr => (h4 r hr).symm)]

theorem BRLoc_gm {n : ℕ} {S : Finset (Qubit n)} (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (hS : ∀ e ∈ g, e.1 ∈ S) : BRLoc S (BRgm g) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · rw [BRgm_apply g hg] at h
    have hc : BRcond g y c := by by_contra h0; exact h (if_neg h0)
    apply hc.1
    intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact hr (hS e he)
  · rw [BRgm_apply g hg, BRgm_apply g hg]
    have : BRcond g y c ↔ BRcond g y' c' := by
      unfold BRcond
      constructor
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [← h1 r hrS, ← h2 r hrS]; exact a r hr
          · exact h4 r hrS
        · rw [← h1 _ (hS e he), ← h2 _ (hS e he)]; exact b e he
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [h1 r hrS, h2 r hrS]; exact a r hr
          · exact h3 r hrS
        · rw [h1 _ (hS e he), h2 _ (hS e he)]; exact b e he
    by_cases hc : BRcond g y c
    · rw [if_pos hc, if_pos (this.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (this.2 h'))]


def BRsrc (n : ℕ) : Operation → ℕ
  | .exchange _ _ d => d
  | .route d down _ => if down then d else d + 1
  | .read => n

def BRchain (n : ℕ) : ℕ → List Operation → ℕ → Prop
  | a, [], b => a = b
  | a, op :: ops, b => BRsrc n op = a ∧ BRchain n (op.targetDepth n) ops b

theorem BRchain_append {n : ℕ} : ∀ {a m b : ℕ} {l1 l2 : List Operation},
    BRchain n a l1 m → BRchain n m l2 b → BRchain n a (l1 ++ l2) b
  | a, m, b, [], l2, h1, h2 => by simp only [BRchain] at h1; subst h1; simpa using h2
  | a, m, b, op :: ops, l2, h1, h2 => by
    simp only [BRchain, List.cons_append] at h1 ⊢
    exact ⟨h1.1, BRchain_append h1.2 h2⟩

theorem BRchain_flatMap {n a : ℕ} {α : Type} (f : α → List Operation) :
    ∀ (ks : List α), (∀ k ∈ ks, BRchain n a (f k) a) → BRchain n a (ks.flatMap f) a
  | [], _ => by simp [BRchain]
  | k :: ks, h => by
    rw [List.flatMap_cons]
    exact BRchain_append (h k List.mem_cons_self)
      (BRchain_flatMap f ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')))

theorem BRchain_down {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n 0 ((List.range k).map fun d => Operation.route d true bit) k
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.map_append]
    refine BRchain_append (BRchain_down bit k) ?_
    simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_up {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n k ((List.range k).reverse.map fun d => Operation.route d false bit) 0
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, BRchain, BRsrc, Operation.targetDepth]
    exact ⟨by simp, BRchain_up bit k⟩

theorem BRchain_load (n k : ℕ) : BRchain n 0 (load k) 0 := by
  unfold load
  refine BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true k)) ?_) (BRchain_up false k)
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_query (n : ℕ) : BRchain n 0 (query n) 0 := by
  unfold query
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true n)) ?_)
    (BRchain_up true n)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_unload (n k : ℕ) : BRchain n 0 (unload n k) 0 := by
  unfold unload
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_down false k) ?_) (BRchain_up true k)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_schedule (n : ℕ) : BRchain n 0 (schedule n) 0 := by
  unfold schedule
  refine BRchain_append (BRchain_append ?_ (BRchain_query n)) ?_
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_load n k)
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_unload n k)

theorem BRchain_get {n : ℕ} : ∀ {a b : ℕ} {l : List Operation}, BRchain n a l b →
    ∀ k (hk : k < l.length), BRsrc n l[k] = if h : k = 0 then a else (l[k-1]'(by omega)).targetDepth n
  | a, b, [], _, k, hk => by simp at hk
  | a, b, op :: ops, h, 0, _ => by simp only [BRchain] at h; simpa using h.1
  | a, b, op :: ops, h, k + 1, hk => by
    simp only [BRchain] at h
    have := BRchain_get h.2 k (by simpa using hk)
    simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [this]
    rcases k with _ | k
    · simp
    · simp

theorem BR_layerDepth_src {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n k = BRsrc n op := by
  have hk : k < (schedule n).length := by
    rcases (List.getElem?_eq_some_iff.1 h) with ⟨hk, _⟩; exact hk
  have hop : (schedule n)[k] = op := (List.getElem?_eq_some_iff.1 h).2
  have := BRchain_get (BRchain_schedule n) k hk
  rw [hop] at this
  rw [this]
  rcases k with _ | k
  · simp [layerDepth]
  · simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel, layerDepth]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

theorem BR_layerDepth_tgt {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n (k+1) = op.targetDepth n := by
  simp [layerDepth, h]

def BRexOK : Operation → Prop
  | .exchange (.address _) _ d => d = 0
  | .exchange .bus _ d => d = 0
  | .exchange (.switch d' _) _ d => d' = d
  | _ => True

theorem BR_exOK_schedule (n : ℕ) : ∀ op ∈ schedule n, BRexOK op := by
  intro op hop
  simp only [schedule, load, query, unload, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_singleton, List.mem_reverse] at hop
  rcases hop with ((⟨k, _, (((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩)⟩ |
      ((((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩) | h)) | ⟨k, _, (((⟨d, _, h⟩ | h) | ⟨d, _, h⟩) | h)⟩) <;>
    subst h <;> simp [BRexOK]

theorem BR_get_some {n k : ℕ} (hk : k < length n) : ∃ op, (schedule n)[k]? = some op :=
  ⟨_, List.getElem?_eq_getElem hk⟩

theorem BR_get_mem {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) : op ∈ schedule n :=
  List.mem_of_getElem? h

theorem BR_mem_trans {n k : ℕ} {t : Transition n} (ht : t ∈ transitions n k) :
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r true d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) (bitFlavor c),true),
          (carrierQ n k (bits d v) 0,false), (q,false)]) ∨
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r false d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) 0,true),
          (carrierQ n k (bits d v) (bitFlavor c),false), (q,true)]) ∨
    (∃ (d : ℕ) (down bit : Bool) (v : Address d) (c : Bool) (s : Fin 3) (old new : Qubit n) (ch : ℕ → Bool),
      (schedule n)[k]? = some (.route d down bit) ∧ s ∈ flavors bit ∧
      (∀ i, i ≠ d → ch i = bits d v i) ∧ ch d = c ∧
      switchQ n d (routeCount n k d) (bits d v) c = some old ∧
      switchQ n d (routeCount n k d + 1) (bits d v) c = some new ∧
      t = monomial [(carrierQ n (k+1) (if down then ch else bits d v) s,true),
            (carrierQ n k (if down then bits d v else ch) s,false), (old,false), (new,true)]) ∨
    (∃ (x' : Address n) (c : Bool), (schedule n)[k]? = some .read ∧
      t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true ∧
      ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x')) := by
  unfold transitions at ht
  rcases hs : (schedule n)[k]? with _ | op
  · rw [hs] at ht; simp at ht
  rw [hs] at ht
  rcases op with ⟨r, into, d⟩ | ⟨d, down, bit⟩ | _
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q, hq, rfl⟩ := ht
    cases into
    · right; left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
    · left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
  · simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, hs', ht⟩ := ht
    right; right; left
    rcases ho : switchQ n d (routeCount n k d) (bits d v) c with _ | old
    · rw [ho] at ht; simp at ht
    rcases hn' : switchQ n d (routeCount n k d + 1) (bits d v) c with _ | new
    · rw [ho, hn'] at ht; simp at ht
    rw [ho, hn'] at ht
    simp only [Option.some.injEq] at ht
    exact ⟨d, down, bit, v, c, s, old, new, _, rfl, hs', fun i hi => if_neg hi, if_pos rfl, ho, hn',
      ht.symm⟩
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x', _, c, _, rfl⟩ := ht
    right; right; right
    refine ⟨x', c, rfl, ?_, ?_⟩
    · simp only [BR_onQubit_outer]
    · intro q; simp


def BRkind {n : ℕ} : Qubit n → ℕ
  | .inl _ => 0
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => 2
  | .inr (.inr _) => 3

def BRlayer {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inl ⟨j, _⟩)) => j.val
  | _ => 0

def BRslice {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inr ⟨_, _, r, _⟩)) => r.val
  | _ => 0

theorem BR_kind_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) : BRkind (carrierQ n k p s) = 1 := rfl
theorem BR_kind_mem {n : ℕ} (a : Address n) : BRkind (memoryQ n a) = 3 := rfl
theorem BR_layer_carrier {n k : ℕ} (hk : k ≤ length n) (p : ℕ → Bool) (s : Fin 3) :
    BRlayer (carrierQ n k p s) = k := by
  simp [BRlayer, carrierQ, Nat.mod_eq_of_lt (show k < length n + 1 by omega)]

theorem BR_switch_some {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) :
    ∃ hd : d < n, q = .inr (.inl (.inr ⟨⟨d,hd⟩, (fun i => p i,
      ⟨r % (visits n d + 1), Nat.mod_lt _ (by omega)⟩, c)⟩)) := by
  unfold switchQ at h
  split_ifs at h with hd
  exact ⟨hd, (Option.some.inj h).symm⟩

theorem BR_kind_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRkind q = 2 := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_slice_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRslice q = r % (visits n d + 1) := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_visits_ge {n d : ℕ} (hd : d < n) : 2 ≤ visits n d := by
  unfold visits; omega

theorem BR_mod_succ_ne {r m : ℕ} (hm : 2 ≤ m) : r % m ≠ (r + 1) % m := by
  rw [Nat.add_mod]
  have h1 : r % m < m := Nat.mod_lt _ (by omega)
  have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h2]
  by_cases h : r % m + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : r % m + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

theorem BR_exchangeQ_kind {n : ℕ} {p : ℕ → Bool} {r : ExchangePort} {c : Bool} {q : Qubit n}
    (h : exchangeQ n p r c = some q) :
    ((∃ pp, q = Sum.inl pp) ∧ ((∃ k, r = .address k) ∨ r = .bus)) ∨
    (∃ d s, r = .switch d s ∧ switchQ n d s p c = some q) := by
  cases r with
  | address k => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inl ⟨k, rfl⟩⟩
  | bus => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inr rfl⟩
  | switch d s => right; exact ⟨d, s, rfl, h⟩



theorem BR_carrier_fp {n k : ℕ} (hk : k ≤ length n) (x : Address n) (p : ℕ → Bool) (s : Fin 3) :
    carrierQ n k p s ∈ footprint n x ↔ ∀ i < layerDepth n k, p i = bits n x i := by
  have hm : k % (length n + 1) = k := Nat.mod_eq_of_lt (by omega)
  unfold footprint carrierQ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]
  rw [hm]

theorem BR_switch_fp {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) :
    q ∈ footprint n x ↔ ∀ i < d, p i = bits n x i := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  unfold footprint
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]

theorem BR_port_nfp {n : ℕ} (x : Address n) (pp : Ports n) : (Sum.inl pp : Qubit n) ∉ footprint n x := by
  unfold footprint; simp

theorem BR_mem_nfp {n : ℕ} (x a : Address n) : memoryQ n a ∉ footprint n x := by
  unfold footprint memoryQ; simp

def BRinB (n : ℕ) (x : Address n) (q : Qubit n) : Prop := (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x
def BRinB' (n : ℕ) (x : Address n) (q : Qubit n) : Prop := BRinB n x q ∨ q = memoryQ n x

def BRwrong (n : ℕ) (x : Address n) (q : Qubit n) : Prop :=
  ∃ (d : Fin n) (v : Fin d.val → Bool) (r : Fin (visits n d + 1)) (c : Bool),
    q = .inr (.inl (.inr ⟨d, (v, r, c)⟩)) ∧ c ≠ bits n x d

theorem BR_switch_wrong {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) (hc : c ≠ bits n x d) : BRwrong n x q := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  exact ⟨⟨d, hd⟩, _, _, c, rfl, hc⟩

theorem BR_inB_aux {n : ℕ} (x : Address n) (q : Qubit n) (hq : BRkind q = 1 ∨ BRkind q = 2) :
    (BRinB n x q ↔ q ∈ footprint n x) ∧ (BRinB' n x q ↔ q ∈ footprint n x) := by
  have h1 : ¬ ∃ p, q = Sum.inl p := by
    rintro ⟨p, rfl⟩; simp [BRkind] at hq
  have h2 : q ≠ memoryQ n x := by
    rintro rfl; simp [BRkind, memoryQ] at hq
  unfold BRinB' BRinB
  constructor
  · constructor
    · rintro (h | h); exact absurd h h1; exact h
    · exact Or.inr
  · constructor
    · rintro ((h | h) | h); exact absurd h h1; exact h; exact absurd h h2
    · exact fun h => Or.inl (Or.inr h)



theorem BR_monomial_op {n : ℕ} (qs : List (Qubit n × Bool)) :
    (monomial qs).operator = BRgm (qs.map fun e => (e.1, e.2, !e.2)) := by
  unfold monomial BRgm
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  rcases e with ⟨q, _ | _⟩
  · simp [BR_lowering]
  · simp [BR_raising]

theorem BR_monomial_supp {n : ℕ} (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ q ∈ qs.map Prod.fst := by
  unfold monomial; simp



def BRwsum {n : ℕ} (g : List (Qubit n × Bool × Bool)) : ℝ :=
  (g.map fun e => pinningWeight e.1 * ((if e.2.1 then (1:ℝ) else 0) - (if e.2.2 then 1 else 0))).sum

def BRgoodG (n k : ℕ) (t : Transition n) (g : List (Qubit n × Bool × Bool)) : Prop :=
  (g.map Prod.fst).Nodup ∧ (∀ e ∈ g, e.1 ∈ t.support) ∧
  (∀ e ∈ g, ∀ a, e.1 = memoryQ n a → e.2.1 = e.2.2) ∧
  (∃ p s, (carrierQ n k p s, false, true) ∈ g) ∧ (∃ p s, (carrierQ n (k+1) p s, true, false) ∈ g) ∧
  BRwsum g = 0

def BRgood (n k : ℕ) (x : Address n) (t : Transition n) : Prop :=
  ∃ gs : List (List (Qubit n × Bool × Bool)), t.operator = (gs.map BRgm).sum ∧
    (∀ g ∈ gs, BRgoodG n k t g) ∧
    ((∀ q ∈ t.support, BRinB' n x q) ∨ (∀ q ∈ t.support, ¬ BRinB n x q) ∨
     (∀ g ∈ gs, (∃ q, (q, false, true) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q) ∧
       (∃ q, (q, true, false) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q)))

theorem BR_pw_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) :
    pinningWeight (carrierQ n k p s) = if s = 0 then 1 else 2 := rfl

theorem BR_pw_kind {n : ℕ} (q : Qubit n) (h : BRkind q = 0 ∨ BRkind q = 2) : pinningWeight q = 1 := by
  rcases q with q | (q | q) | q
  · rfl
  · simp [BRkind] at h
  · rfl
  · simp [BRkind] at h

theorem BR_bitFlavor_ne {c : Bool} : bitFlavor c ≠ 0 := by cases c <;> decide


theorem BR_good_exch {n k d : ℕ} (hk : k < length n) (x : Address n) (p : ℕ → Bool)
    (s1 s0 : Fin 3) (q : Qubit n) (b : Bool) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false), (q, b)])
    (hq : BRkind q = 0 ∨ BRkind q = 2)
    (hd0 : layerDepth n k = d) (hd1 : layerDepth n (k+1) = d)
    (hqB : BRinB n x q ↔ ∀ i < d, p i = bits n x i)
    (hw : pinningWeight (carrierQ n (k+1) p s1) - pinningWeight (carrierQ n k p s0) +
      (if b then 1 else -1) = 0) : BRgood n k x t := by
  subst ht
  set g : List (Qubit n × Bool × Bool) :=
    [(carrierQ n (k+1) p s1, true, false), (carrierQ n k p s0, false, true), (q, b, !b)] with hg
  have hne01 : carrierQ n (k+1) p s1 ≠ carrierQ n k p s0 := by
    intro h; have := congrArg BRlayer h
    rw [BR_layer_carrier (by omega), BR_layer_carrier (by omega)] at this; omega
  have hne0q : carrierQ n k p s0 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  have hne1q : carrierQ n (k+1) p s1 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p, s0, by simp [hg]⟩, ⟨p, s1, by simp [hg]⟩, ?_⟩
    · simp [hg, hne01, hne0q, hne1q]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · have := BR_pw_kind q hq
      unfold BRwsum; cases b <;> simp [hg] at hw ⊢ <;> linarith
  · have hc1 := BR_carrier_fp (show k+1 ≤ length n by omega) x p s1
    have hc0 := BR_carrier_fp (show k ≤ length n by omega) x p s0
    rw [hd1] at hc1; rw [hd0] at hc0
    have a1 := BR_inB_aux x (carrierQ n (k+1) p s1) (Or.inl (BR_kind_carrier _ _))
    have a0 := BR_inB_aux x (carrierQ n k p s0) (Or.inl (BR_kind_carrier _ _))
    by_cases hP : ∀ i < d, p i = bits n x i
    · left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact a1.2.2 (hc1.2 hP)
      · exact a0.2.2 (hc0.2 hP)
      · exact Or.inl (hqB.2 hP)
    · right; left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · rw [a1.1, hc1]; exact hP
      · rw [a0.1, hc0]; exact hP
      · rw [hqB]; exact hP


theorem BR_good_route {n k d R : ℕ} (hk : k < length n) (x : Address n) (pp p1 p0 : ℕ → Bool)
    (c : Bool) (s : Fin 3) (old new : Qubit n) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p1 s, true), (carrierQ n k p0 s, false), (old, false),
      (new, true)])
    (ho : switchQ n d R pp c = some old) (hnw : switchQ n d (R+1) pp c = some new)
    (hA : (carrierQ n (k+1) p1 s ∈ footprint n x → ∀ i < d, pp i = bits n x i) ∧
      (carrierQ n k p0 s ∈ footprint n x → ∀ i < d, pp i = bits n x i))
    (hB : (∀ i < d, pp i = bits n x i) → c = bits n x d →
      carrierQ n (k+1) p1 s ∈ footprint n x ∧ carrierQ n k p0 s ∈ footprint n x) :
    BRgood n k x t := by
  subst ht
  set C1 := carrierQ n (k+1) p1 s with hC1
  set C0 := carrierQ n k p0 s with hC0
  set g : List (Qubit n × Bool × Bool) :=
    [(C1, true, false), (C0, false, true), (old, false, true), (new, true, false)] with hg
  have h1 : BRkind C1 = 1 := BR_kind_carrier _ _
  have h0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hl1 : BRlayer C1 = k + 1 := BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have ko := BR_kind_switch ho
  have kn := BR_kind_switch hnw
  have hne01 : C1 ≠ C0 := by intro h; have := congrArg BRlayer h; omega
  have hne1o : C1 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne1n : C1 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hne0o : C0 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne0n : C0 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hd : d < n := (BR_switch_some ho).1
  have hneon : old ≠ new := by
    intro h; have := congrArg BRslice h
    rw [BR_slice_switch ho, BR_slice_switch hnw] at this
    exact BR_mod_succ_ne (by have := BR_visits_ge hd; omega) this
  have a1 := BR_inB_aux x C1 (Or.inl h1)
  have a0 := BR_inB_aux x C0 (Or.inl h0)
  have ao := BR_inB_aux x old (Or.inr ko)
  have an := BR_inB_aux x new (Or.inr kn)
  have fo := BR_switch_fp ho x
  have fn := BR_switch_fp hnw x
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p0, s, by simp [hg, hC0]⟩, ⟨p1, s, by simp [hg, hC1]⟩, ?_⟩
    · simp [hg, hne01, hne1o, hne1n, hne0o, hne0n, hneon]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl | rfl <;>
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · unfold BRwsum; simp [hg, hC1, hC0, BR_pw_carrier, BR_pw_kind old (Or.inr ko), BR_pw_kind new (Or.inr kn)]
  · by_cases hP : ∀ i < d, pp i = bits n x i
    · by_cases hc : c = bits n x d
      · left
        intro q hq
        rw [BR_monomial_supp] at hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact a1.2.2 (hB hP hc).1
        · exact a0.2.2 (hB hP hc).2
        · exact ao.2.2 (fo.2 hP)
        · exact an.2.2 (fn.2 hP)
      · right; right
        intro g' hg'
        simp only [List.mem_singleton] at hg'
        subst hg'
        exact ⟨⟨old, by simp [hg], fo.2 hP, BR_switch_wrong ho x hc⟩,
          ⟨new, by simp [hg], fn.2 hP, BR_switch_wrong hnw x hc⟩⟩
    · right; left
      intro q hq
      rw [BR_monomial_supp] at hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [a1.1]; exact fun h => hP (hA.1 h)
      · rw [a0.1]; exact fun h => hP (hA.2 h)
      · rw [ao.1, fo]; exact hP
      · rw [an.1, fn]; exact hP

theorem BR_bits_eq_iff {n : ℕ} (x x' : Address n) : (∀ i < n, bits n x' i = bits n x i) ↔ x' = x := by
  constructor
  · intro h; funext i; have := h i.val i.2; simpa [bits] using this
  · rintro rfl _ _; rfl

theorem BR_good_read {n k : ℕ} (hk : k < length n) (x x' : Address n) (c : Bool) (t : Transition n)
    (hop : t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true)
    (hsupp : ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x'))
    (hd0 : layerDepth n k = n) (hd1 : layerDepth n (k+1) = n) : BRgood n k x t := by
  set p := bits n x' with hp
  set C1 := carrierQ n (k+1) p (bitFlavor c) with hC1
  set C1' := carrierQ n (k+1) p (bitFlavor (!c)) with hC1'
  set C0 := carrierQ n k p (bitFlavor c) with hC0
  set m := memoryQ n x' with hm
  set ga : List (Qubit n × Bool × Bool) := [(C1, true, false), (C0, false, true), (m, false, false)]
    with hga
  set gb : List (Qubit n × Bool × Bool) := [(C1', true, false), (C0, false, true), (m, true, true)]
    with hgb
  have hl1 : ∀ s, BRlayer (carrierQ n (k+1) p s) = k + 1 := fun s => BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have hk1 : ∀ s, BRkind (carrierQ n (k+1) p s) = 1 := fun s => BR_kind_carrier _ _
  have hk0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hkm : BRkind m = 3 := BR_kind_mem _
  have hne10 : ∀ s, carrierQ n (k+1) p s ≠ C0 := by
    intro s h; have := congrArg BRlayer h; rw [hl1, hl0] at this; omega
  have hne1m : ∀ s, carrierQ n (k+1) p s ≠ m := by
    intro s h; have := congrArg BRkind h; rw [hk1, hkm] at this; omega
  have hne0m : C0 ≠ m := by intro h; have := congrArg BRkind h; omega
  have hsupp1 : ∀ s, s ≠ 0 → carrierQ n (k+1) p s ∈ t.support := by
    intro s hs; rw [hsupp]; right
    match s, hs with
    | 1, _ => left; rfl
    | 2, _ => right; left; rfl
  have hgood : ∀ (s : Fin 3) (b : Bool), s ≠ 0 →
      BRgoodG n k t [(carrierQ n (k+1) p s, true, false), (C0, false, true), (m, b, b)] := by
    intro s b hs
    refine ⟨?_, ?_, ?_, ⟨p, bitFlavor c, by simp [hC0]⟩, ⟨p, s, by simp⟩, ?_⟩
    · simp [hne10 s, hne1m s, hne0m]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hsupp1 s hs
      · rw [hsupp]; left; rfl
      · rw [hsupp]; right; right; right; rfl
    · intro e he a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; dsimp only at this; rw [hk1, BR_kind_mem] at this; omega
      · have := congrArg BRkind ha; dsimp only at this; rw [hk0, BR_kind_mem] at this; omega
      · rfl
    · unfold BRwsum
      simp [hC0, BR_pw_carrier, hs, BR_bitFlavor_ne]
  refine ⟨[ga, gb], ?_, ?_, ?_⟩
  · rw [hop]; simp [hga, hgb, BRgm, BR_raising, BR_lowering, mul_assoc]
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hgood _ false BR_bitFlavor_ne
    · exact hgood _ true BR_bitFlavor_ne
  · have hcf : ∀ j (s : Fin 3), j ≤ length n → layerDepth n j = n →
        (carrierQ n j p s ∈ footprint n x ↔ x' = x) := by
      intro j s hj hdj
      rw [BR_carrier_fp hj, hdj, hp, BR_bits_eq_iff]
    by_cases hx : x' = x
    · left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf k _ (by omega) hd0).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · right; rw [hm, hx]
    · right; left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf k _ (by omega) hd0]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rintro (⟨pp, hpp⟩ | h)
        · simp [hm, memoryQ] at hpp
        · exact BR_mem_nfp x x' h

theorem BR_ch_fp {n d : ℕ} (ch pp : ℕ → Bool) (c : Bool) (hch : ∀ i, i ≠ d → ch i = pp i)
    (hchd : ch d = c) (x : Address n) :
    (∀ i < d + 1, ch i = bits n x i) ↔ (∀ i < d, pp i = bits n x i) ∧ c = bits n x d := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hch i (by omega)]; exact h i (by omega)
    · rw [← hchd]; exact h d (by omega)
  · rintro ⟨h1, h2⟩ i hi
    by_cases hid : i = d
    · subst hid; rw [hchd]; exact h2
    · rw [hch i hid]; exact h1 i (by omega)

theorem BR_all_good {n k : ℕ} (hk : k < length n) (x : Address n) {t : Transition n}
    (ht : t ∈ transitions n k) : BRgood n k x t := by
  rcases BR_mem_trans ht with ⟨r, d, v, c, q, hs, hq, rfl⟩ | ⟨r, d, v, c, q, hs, hq, rfl⟩ |
    ⟨d, down, bit, v, c, s, old, new, ch, hs, _, hch, hchd, ho, hnw, rfl⟩ | ⟨x', c, hs, hop, hsupp⟩
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 := BR_layerDepth_src hs
    have hd1 := BR_layerDepth_tgt hs
    have hcf := BR_ch_fp ch (bits d v) c hch hchd x
    cases down
    · simp only [Bool.false_eq_true, if_false, ↓reduceIte]
      simp only [BRsrc, Bool.false_eq_true, if_false, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, Bool.false_eq_true, if_false, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨id, fun h => h.1⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨hP, hP, hc⟩
    · simp only [if_true, ↓reduceIte]
      simp only [BRsrc, if_true, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, if_true, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨fun h => h.1, id⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨⟨hP, hc⟩, hP⟩
  · have hd0 : layerDepth n k = n := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = n := by rw [BR_layerDepth_tgt hs]; rfl
    exact BR_good_read hk x x' c t hop hsupp hd0 hd1




set_option backward.isDefEq.respectTransparency false in
theorem MV_series {a : Type} [Fintype a] {inst : DecidableEq a} (X : Matrix a a ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

theorem MV_intertwine {a b : Type} [Fintype a] {inst : DecidableEq a} [Fintype b] {instb : DecidableEq b}
    (X : Matrix a a ℂ) (Y : Matrix b b ℂ) (V : Matrix a b ℂ) (h : X * V = V * Y) :
    NormedSpace.exp X * V = V * NormedSpace.exp Y := by
  have hp : ∀ n : ℕ, X ^ n * V = V * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  let gR : Matrix a a ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => M * V, map_zero' := Matrix.zero_mul V,
      map_add' := fun M N => Matrix.add_mul M N V }
  let gL : Matrix b b ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => V * M, map_zero' := Matrix.mul_zero V,
      map_add' := fun M N => Matrix.mul_add V M N }
  have h1 := (MV_series (inst := inst) X).map gR (Continuous.matrix_mul continuous_id continuous_const)
  have h2 := (MV_series (inst := instb) Y).map gL (Continuous.matrix_mul continuous_const continuous_id)
  have heq : (gR ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) =
      (gL ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Y ^ n) := by
    funext n
    simp only [Function.comp, gR, gL, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [heq] at h1
  exact h1.unique h2

theorem MV_gibbs_comm {S : Type} [Fintype S] {inst : DecidableEq S} (P K : Matrix S S ℂ) (b : ℂ)
    (h : Commute P K) :
    Commute P ((NormedSpace.exp (b • K)).trace⁻¹ • NormedSpace.exp (b • K)) :=
  (Commute.exp_right (h.smul_right b)).smul_right _

theorem MV_gibbs_comm2 {S T : Type} [Fintype S] {inst : DecidableEq S} [Fintype T] [DecidableEq T]
    (K : Matrix S S ℂ) (W : Matrix S T ℂ) (M L : Matrix T T ℂ) (b : ℂ)
    (hKW : K * W = W * M) (hWW : Wᴴ * W = 1) (hLM : Commute L M) :
    Commute L (Wᴴ * ((NormedSpace.exp (b • K)).trace⁻¹ • NormedSpace.exp (b • K)) * W) := by
  have hi : NormedSpace.exp (b • K) * W = W * NormedSpace.exp (b • M) :=
    MV_intertwine _ _ W (by rw [Matrix.smul_mul, hKW, Matrix.mul_smul])
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  exact (Commute.exp_right (hLM.smul_right b)).smul_right _

theorem MV_comm_entry {S : Type} [Fintype S] (f : S → Prop) (G : Matrix S S ℂ)
    (h : Commute (Matrix.diagonal fun i => if f i then (1:ℂ) else 0) G) :
    ∀ i j, G i j ≠ 0 → (f i ↔ f j) := by
  intro i j hG
  have := congrFun (congrFun h.eq i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  by_cases hi : f i <;> by_cases hj : f j
  · exact iff_of_true hi hj
  · rw [if_pos hi, if_neg hj] at this; exact absurd (by simpa using this) hG
  · rw [if_neg hi, if_pos hj] at this; exact absurd (by simpa using this.symm) hG
  · exact iff_of_false hi hj

theorem MV_entry_comm {S : Type} [Fintype S] (f : S → Prop) (G : Matrix S S ℂ)
    (h : ∀ i j, G i j ≠ 0 → (f i ↔ f j)) :
    Commute (Matrix.diagonal fun i => if f i then (1:ℂ) else 0) G := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hG : G i j = 0
  · rw [hG]; ring
  · have := h i j hG
    by_cases hi : f i
    · rw [if_pos hi, if_pos (this.1 hi)]; ring
    · rw [if_neg hi, if_neg (fun hj => hi (this.2 hj))]; ring

theorem MV_ptl_comm {P O : Type} [Fintype P] [Fintype O] {instP : DecidableEq P}
    (X : Matrix (P × O) (P × O) ℂ)
    (K : Matrix O O ℂ) (L : Matrix (P × O) (P × O) ℂ)
    (hL : ∀ t t', L t t' = @ite ℂ (t.1 = t'.1) (instP t.1 t'.1) (K t.2 t'.2) 0) (h : Commute L X) :
    WildeQIT.partialTraceLeft X * K = K * WildeQIT.partialTraceLeft X := by
  have k1 : WildeQIT.partialTraceLeft X * K = WildeQIT.partialTraceLeft (X * L) := by
    ext o o'
    simp only [Matrix.mul_apply, WildeQIT.partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.sum_mul, hL, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    simp
  have k2 : K * WildeQIT.partialTraceLeft X = WildeQIT.partialTraceLeft (L * X) := by
    ext o o'
    simp only [Matrix.mul_apply, WildeQIT.partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.mul_sum, hL, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    simp
  rw [k1, k2, h.eq]

theorem MV_star01 (P : Prop) [Decidable P] : star (if P then (1:ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp



def MVvac (n : ℕ) (z : Address n) (u : Basis n) : Prop := ∀ q ∈ footprint n z, u q = false

def MVvA (n : ℕ) (z : Address n) (a : AuxBasis n) : Prop :=
  ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n z → a q = false

theorem MV_vac_asm {n : ℕ} (z : Address n) (p : PortBasis n) (a : AuxBasis n) (D : Database n) :
    MVvac n z (assemble n p a D) ↔ MVvA n z a := by
  constructor
  · intro h q hq; exact h _ hq
  · intro h q hq
    rcases q with pp | (q | m)
    · exact absurd hq (BR_port_nfp z pp)
    · exact h q hq
    · exact absurd hq (BR_mem_nfp z m)

def MVPz (n : ℕ) (z : Address n) (M : Op (Basis n)) : Prop :=
  ∀ y c, M y c ≠ 0 → (MVvac n z y ↔ MVvac n z c)

def MVQ (n : ℕ) (x : Address n) (D : Database n) (M : Op (Basis n)) : Prop :=
  ∀ (p p' : PortBasis n) (a a' : AuxBasis n), MVvA n x a → MVvA n x a' →
    M (assemble n p a D) (assemble n p' a' D) =
      if p = p' then M (assemble n (fun _ => false) a D) (assemble n (fun _ => false) a' D) else 0

theorem MVPz_add {n : ℕ} {z : Address n} {M N : Op (Basis n)} (hM : MVPz n z M) (hN : MVPz n z N) :
    MVPz n z (M + N) := by
  intro y c h
  rw [Matrix.add_apply] at h
  by_cases h1 : M y c = 0
  · rw [h1, zero_add] at h; exact hN y c h
  · exact hM y c h1

theorem MVPz_smul {n : ℕ} {z : Address n} {M : Op (Basis n)} (s : ℂ) (hM : MVPz n z M) :
    MVPz n z (s • M) := by
  intro y c h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact hM y c (right_ne_zero_of_mul h)

theorem MVPz_ct {n : ℕ} {z : Address n} {M : Op (Basis n)} (hM : MVPz n z M) :
    MVPz n z M.conjTranspose := by
  intro y c h
  rw [Matrix.conjTranspose_apply] at h
  exact (hM c y (fun h0 => h (by rw [h0, star_zero]))).symm

theorem MVPz_lsum {n : ℕ} {z : Address n} : ∀ (l : List (Op (Basis n))), (∀ M ∈ l, MVPz n z M) →
    MVPz n z l.sum
  | [], _ => by intro y c h; simp at h
  | M :: l, h => by
    rw [List.sum_cons]
    exact MVPz_add (h M (by simp)) (MVPz_lsum l (fun N hN => h N (by simp [hN])))

theorem MVQ_add {n : ℕ} {x : Address n} {D : Database n} {M N : Op (Basis n)}
    (hM : MVQ n x D M) (hN : MVQ n x D N) : MVQ n x D (M + N) := by
  intro p p' a a' hv hv'
  simp only [Matrix.add_apply]
  rw [hM p p' a a' hv hv', hN p p' a a' hv hv']
  split_ifs <;> simp

theorem MVQ_smul {n : ℕ} {x : Address n} {D : Database n} {M : Op (Basis n)} (s : ℂ)
    (hM : MVQ n x D M) : MVQ n x D (s • M) := by
  intro p p' a a' hv hv'
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hM p p' a a' hv hv']
  split_ifs <;> simp

theorem MVQ_ct {n : ℕ} {x : Address n} {D : Database n} {M : Op (Basis n)}
    (hM : MVQ n x D M) : MVQ n x D M.conjTranspose := by
  intro p p' a a' hv hv'
  simp only [Matrix.conjTranspose_apply]
  rw [hM p' p a' a hv' hv]
  by_cases h : p = p'
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem MVQ_lsum {n : ℕ} {x : Address n} {D : Database n} : ∀ (l : List (Op (Basis n))),
    (∀ M ∈ l, MVQ n x D M) → MVQ n x D l.sum
  | [], _ => by intro p p' a a' _ _; simp
  | M :: l, h => by
    rw [List.sum_cons]
    exact MVQ_add (h M (by simp)) (MVQ_lsum l (fun N hN => h N (by simp [hN])))



def MVcls (n : ℕ) (z : Address n) (g : List (Qubit n × Bool × Bool)) : Prop :=
  (∀ e ∈ g, e.1 ∉ footprint n z ∧ ∀ pp, e.1 ≠ Sum.inl pp) ∨
  ((∃ e ∈ g, e.1 ∈ footprint n z ∧ e.2.1 = true) ∧ (∃ e ∈ g, e.1 ∈ footprint n z ∧ e.2.2 = true))

theorem MV_gm_P {n : ℕ} (z : Address n) (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (hc : MVcls n z g) : MVPz n z (BRgm g) := by
  intro yv cv h
  rw [BRgm_apply g hg] at h
  have hcond : BRcond g yv cv := by
    by_contra hc'; exact h (if_neg hc')
  rcases hc with h1 | ⟨⟨e, he, hez, he1⟩, ⟨e', he', hez', he2⟩⟩
  · have hnot : ∀ q ∈ footprint n z, q ∉ g.map Prod.fst := by
      intro q hq hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      exact (h1 e he).1 hq
    constructor
    · intro hv q hq
      rw [← hcond.1 q (hnot q hq)]; exact hv q hq
    · intro hv q hq
      rw [hcond.1 q (hnot q hq)]; exact hv q hq
  · have hy : yv e.1 = true := by rw [(hcond.2 e he).1, he1]
    have hc2 : cv e'.1 = true := by rw [(hcond.2 e' he').2, he2]
    constructor
    · intro hv; have := hv _ hez; rw [hy] at this; exact absurd this (by decide)
    · intro hv; have := hv _ hez'; rw [hc2] at this; exact absurd this (by decide)

theorem MV_asm_nonport {n : ℕ} (p p' : PortBasis n) (a : AuxBasis n) (D : Database n) (q : Qubit n)
    (hq : ∀ pp, q ≠ Sum.inl pp) : assemble n p a D q = assemble n p' a D q := by
  rcases q with pp | (q | m)
  · exact absurd rfl (hq pp)
  · rfl
  · rfl

theorem MV_asm_eq_iff {n : ℕ} (p p0 : PortBasis n) (a a' : AuxBasis n) (D : Database n) (r : Qubit n) :
    (assemble n p a D r = assemble n p a' D r ↔ assemble n p0 a D r = assemble n p0 a' D r) := by
  rcases r with pp | (q | m)
  · exact iff_of_true rfl rfl
  · exact Iff.rfl
  · exact Iff.rfl

theorem MV_gm_Q {n : ℕ} (x : Address n) (D : Database n) (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (hc : MVcls n x g) : MVQ n x D (BRgm g) := by
  intro p p' a a' hv hv'
  simp only [BRgm_apply g hg]
  rcases hc with h1 | ⟨⟨e, he, hez, he1⟩, _⟩
  · by_cases hpp : p = p'
    · subst hpp
      rw [if_pos rfl]
      refine if_congr ?_ rfl rfl
      unfold BRcond
      constructor
      · rintro ⟨ho, hon⟩
        refine ⟨fun r hr => (MV_asm_eq_iff p _ a a' D r).1 (ho r hr), fun e he => ?_⟩
        rw [MV_asm_nonport _ p a D e.1 (h1 e he).2, MV_asm_nonport _ p a' D e.1 (h1 e he).2]
        exact hon e he
      · rintro ⟨ho, hon⟩
        refine ⟨fun r hr => (MV_asm_eq_iff p _ a a' D r).2 (ho r hr), fun e he => ?_⟩
        rw [MV_asm_nonport _ (fun _ => false) a D e.1 (h1 e he).2,
          MV_asm_nonport _ (fun _ => false) a' D e.1 (h1 e he).2]
        exact hon e he
    · rw [if_neg hpp, if_neg]
      rintro ⟨ho, _⟩
      apply hpp; funext pp
      have hnot : (Sum.inl pp : Qubit n) ∉ g.map Prod.fst := by
        intro hm
        obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
        exact (h1 e he).2 pp hee
      exact ho _ hnot
  · have hvx : ∀ p0 : PortBasis n, ¬ BRcond g (assemble n p0 a D) (assemble n p' a' D) ∧
        ¬ BRcond g (assemble n p0 a D) (assemble n (fun _ => false) a' D) := by
      intro p0
      have hz : assemble n p0 a D e.1 = false := (MV_vac_asm x p0 a D).2 hv _ hez
      constructor
      · intro hcnd; have := (hcnd.2 e he).1; rw [hz, he1] at this; exact absurd this (by decide)
      · intro hcnd; have := (hcnd.2 e he).1; rw [hz, he1] at this; exact absurd this (by decide)
    rw [if_neg (hvx p).1, if_neg (hvx (fun _ => false)).2]
    split_ifs <;> rfl

theorem MV_cls_of_trans {n k : ℕ} (z : Address n) {t : Transition n} (hk : k < length n)
    (ht : t ∈ transitions n k) :
    ∃ gs : List (List (Qubit n × Bool × Bool)), t.operator = (gs.map BRgm).sum ∧
      ∀ g ∈ gs, (g.map Prod.fst).Nodup ∧ MVcls n z g := by
  obtain ⟨gs, hop, hgood, hcl⟩ := BR_all_good hk z ht
  refine ⟨gs, hop, fun g hg => ⟨(hgood g hg).1, ?_⟩⟩
  obtain ⟨_, hsupp, _, ⟨p0, s0, h0⟩, ⟨p1, s1, h1⟩, _⟩ := hgood g hg
  have hcar : ∀ kk p s, BRinB' n z (carrierQ n kk p s) → carrierQ n kk p s ∈ footprint n z := by
    intro kk p s hB
    rcases hB with (⟨pp, hpp⟩ | hf) | hm
    · have h' := congrArg BRkind hpp
      rw [BR_kind_carrier] at h'
      exact absurd h' (by simp [BRkind])
    · exact hf
    · have h' := congrArg BRkind hm
      rw [BR_kind_carrier, BR_kind_mem] at h'
      exact absurd h' (by decide)
  rcases hcl with ha | hb | hc
  · right
    exact ⟨⟨_, h1, hcar _ _ _ (ha _ (hsupp _ h1)), rfl⟩, ⟨_, h0, hcar _ _ _ (ha _ (hsupp _ h0)), rfl⟩⟩
  · left
    intro e he
    have := hb _ (hsupp e he)
    exact ⟨fun hf => this (Or.inr hf), fun pp hpp => this (Or.inl ⟨pp, hpp⟩)⟩
  · right
    obtain ⟨⟨q, hq, hqf, _⟩, ⟨q', hq', hqf', _⟩⟩ := hc g hg
    exact ⟨⟨_, hq', hqf', rfl⟩, ⟨_, hq, hqf, rfl⟩⟩

theorem MV_trans_P {n k : ℕ} (z : Address n) {t : Transition n} (hk : k < length n)
    (ht : t ∈ transitions n k) : MVPz n z t.operator := by
  obtain ⟨gs, hop, hg⟩ := MV_cls_of_trans z hk ht
  rw [hop]
  apply MVPz_lsum
  intro M hM
  obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hM
  exact MV_gm_P z g (hg g hg').1 (hg g hg').2

theorem MV_trans_Q {n k : ℕ} (x : Address n) (D : Database n) {t : Transition n} (hk : k < length n)
    (ht : t ∈ transitions n k) : MVQ n x D t.operator := by
  obtain ⟨gs, hop, hg⟩ := MV_cls_of_trans x hk ht
  rw [hop]
  apply MVQ_lsum
  intro M hM
  obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hM
  exact MV_gm_Q x D g (hg g hg').1 (hg g hg').2

theorem MV_ham_P {n : ℕ} (Ω : ℝ) (z : Address n) : MVPz n z (hamiltonian n Ω) := by
  unfold hamiltonian
  apply MVPz_lsum
  intro M hM
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hM
  apply MVPz_lsum
  intro M' hM'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hM'
  unfold interaction
  have := MV_trans_P z (List.mem_range.1 hk) ht
  exact MVPz_smul _ (MVPz_add this (MVPz_ct this))

theorem MV_ham_Q {n : ℕ} (Ω : ℝ) (x : Address n) (D : Database n) : MVQ n x D (hamiltonian n Ω) := by
  unfold hamiltonian
  apply MVQ_lsum
  intro M hM
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hM
  apply MVQ_lsum
  intro M' hM'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hM'
  unfold interaction
  have := MV_trans_Q x D (List.mem_range.1 hk) ht
  exact MVQ_smul _ (MVQ_add this (MVQ_ct this))



def MVER (n : ℕ) (Δ : ℝ) (u : Basis n) : ℝ := ∑ q, Δ * pinningWeight q * (if u q then 1 else 0)

theorem MV_number_eq {n : ℕ} (q : Qubit n) :
    number q = Matrix.diagonal (fun u : Basis n => if u q then (1:ℂ) else 0) := by
  ext u v
  simp only [number, onQubit, outer, ket, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; cases u q <;> simp
  · rw [if_neg huv]
    split_ifs with h1 h2 h3 <;> try simp
    all_goals (apply huv; funext r; by_cases hr : r = q
               · subst hr; simp_all
               · exact h1 r hr)

theorem MV_pinning_eq (n : ℕ) (Δ : ℝ) :
    pinning n Δ = Matrix.diagonal (fun u => ((MVER n Δ u : ℝ) : ℂ)) := by
  unfold pinning
  ext u v
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, MV_number_eq, Matrix.diagonal_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp only [if_true, MVER]; push_cast
    apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp
  · simp [huv]

theorem MV_pin_P {n : ℕ} (Δ : ℝ) (z : Address n) : MVPz n z (pinning n Δ) := by
  intro y c h
  rw [MV_pinning_eq, Matrix.diagonal_apply] at h
  by_cases hyc : y = c
  · subst hyc; exact Iff.rfl
  · exact absurd (if_neg hyc) h

theorem MV_phys_P {n : ℕ} (Ω Δ : ℝ) (z : Address n) : MVPz n z (physicalHamiltonian n Ω Δ) :=
  MVPz_add (MV_ham_P Ω z) (MV_pin_P Δ z)

theorem MV_K_P {n : ℕ} (Ω Δ : ℝ) (D : Database n) (z : Address n) (i j : Sector n)
    (h : sectorHamiltonian n Ω Δ D i j ≠ 0) : MVvA n z i.2 ↔ MVvA n z j.2 := by
  have := MV_phys_P Ω Δ z (assemble n i.1 i.2 D) (assemble n j.1 j.2 D) h
  rwa [MV_vac_asm, MV_vac_asm] at this



def MVres (n : ℕ) (x y : Address n) (a : AuxBasis n) : OutsideBasis n x y := fun q => a q.val

theorem MV_cfg_out {n : ℕ} {x y : Address n} (o : OutsideBasis n x y) (q : Outside n x y) :
    outsideConfig n x y o q.val = o q := by
  unfold outsideConfig
  split
  · rfl
  · rename_i hc; exact absurd q.property hc

theorem MV_cfg_in {n : ℕ} {x y : Address n} (o : OutsideBasis n x y) (q : Auxiliary n)
    (h : ¬ (Sum.inr (Sum.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y) :
    outsideConfig n x y o q = false := by
  unfold outsideConfig
  split
  · rename_i hc; exact absurd hc h
  · rfl

theorem MV_vacxy {n : ℕ} {x y : Address n} (a : AuxBasis n) :
    (MVvA n x a ∧ MVvA n y a) ↔
      ∀ q : Auxiliary n, ¬ (Sum.inr (Sum.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y → a q = false := by
  constructor
  · rintro ⟨hx, hy⟩ q hq
    rcases Finset.mem_union.1 (not_not.1 hq) with h | h
    · exact hx q h
    · exact hy q h
  · intro h
    exact ⟨fun q hq => h q (fun hn => hn (Finset.mem_union_left _ hq)),
      fun q hq => h q (fun hn => hn (Finset.mem_union_right _ hq))⟩

theorem MV_cfg_vac {n : ℕ} {x y : Address n} (o : OutsideBasis n x y) :
    MVvA n x (outsideConfig n x y o) ∧ MVvA n y (outsideConfig n x y o) :=
  (MV_vacxy _).2 (fun q hq => MV_cfg_in o q hq)

theorem MV_res_cfg {n : ℕ} {x y : Address n} (o : OutsideBasis n x y) :
    MVres n x y (outsideConfig n x y o) = o := by
  funext q; exact MV_cfg_out o q

theorem MV_cfg_res {n : ℕ} {x y : Address n} (a : AuxBasis n) (hv : MVvA n x a ∧ MVvA n y a) :
    outsideConfig n x y (MVres n x y a) = a := by
  funext q
  by_cases h : (Sum.inr (Sum.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y
  · exact MV_cfg_out (MVres n x y a) ⟨q, h⟩
  · rw [MV_cfg_in _ q h, (MV_vacxy a).1 hv q h]

theorem MV_range {n : ℕ} {x y : Address n} (a : AuxBasis n) (o : OutsideBasis n x y) :
    a = outsideConfig n x y o ↔ (MVvA n x a ∧ MVvA n y a) ∧ o = MVres n x y a := by
  constructor
  · rintro rfl; exact ⟨MV_cfg_vac o, (MV_res_cfg o).symm⟩
  · rintro ⟨hv, rfl⟩; exact (MV_cfg_res a hv).symm

theorem MV_sumE {n : ℕ} {x y : Address n} (a : AuxBasis n) (f : OutsideBasis n x y → ℂ) :
    ∑ o, (if a = outsideConfig n x y o then (1:ℂ) else 0) * f o =
      if (MVvA n x a ∧ MVvA n y a) then f (MVres n x y a) else 0 := by
  by_cases hv : MVvA n x a ∧ MVvA n y a
  · rw [if_pos hv, Finset.sum_eq_single (MVres n x y a)]
    · rw [if_pos (MV_cfg_res a hv).symm, one_mul]
    · intro o _ ho
      rw [if_neg (fun h => ho ((MV_range a o).1 h).2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro o _
    rw [if_neg (fun h => hv ((MV_range a o).1 h).1), zero_mul]

theorem MV_EωE {n : ℕ} {x y : Address n} (ω : Op (OutsideBasis n x y)) (a a' : AuxBasis n) :
    ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) a a' =
      if (MVvA n x a ∧ MVvA n y a) ∧ (MVvA n x a' ∧ MVvA n y a') then
        ω (MVres n x y a) (MVres n x y a') else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, MV_star01]
  simp only [MV_sumE a (fun o => ω o _)]
  simp only [mul_comm _ (if a' = outsideConfig n x y _ then (1:ℂ) else 0)]
  rw [MV_sumE a' (fun o => if (MVvA n x a ∧ MVvA n y a) then ω (MVres n x y a) o else 0)]
  by_cases h1 : MVvA n x a ∧ MVvA n y a <;> by_cases h2 : MVvA n x a' ∧ MVvA n y a' <;> simp [h1, h2]

theorem MV_asm_inj {n : ℕ} {p p' : PortBasis n} {a a' : AuxBasis n} {D : Database n}
    (h : assemble n p a D = assemble n p' a' D) : p = p' ∧ a = a' :=
  ⟨funext fun q => congrFun h (Sum.inl q), funext fun q => congrFun h (Sum.inr (Sum.inl q))⟩

def MVc (n : ℕ) (Δ : ℝ) (D : Database n) (p : PortBasis n) : ℂ :=
  ((MVER n Δ (assemble n p (fun _ => false) D) : ℝ) : ℂ)

theorem MVER_split {n : ℕ} (Δ : ℝ) (u : Basis n) :
    MVER n Δ u = ∑ pp : Ports n, Δ * pinningWeight (Sum.inl pp : Qubit n) * (if u (Sum.inl pp) then 1 else 0) +
      ∑ q : Auxiliary n, Δ * pinningWeight (Sum.inr (Sum.inl q) : Qubit n) *
        (if u (Sum.inr (Sum.inl q)) then 1 else 0) +
      ∑ m : Address n, Δ * pinningWeight (Sum.inr (Sum.inr m) : Qubit n) *
        (if u (Sum.inr (Sum.inr m)) then 1 else 0) := by
  unfold MVER
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

theorem MV_ER_split {n : ℕ} {x y : Address n} (Δ : ℝ) (D : Database n) (p : PortBasis n)
    (o : OutsideBasis n x y) :
    MVER n Δ (assemble n p (outsideConfig n x y o) D) = MVER n Δ (assemble n p (fun _ => false) D) +
      ∑ q : Outside n x y, if o q then Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) else 0 := by
  rw [MVER_split, MVER_split]
  have haux : ∑ q : Auxiliary n, Δ * pinningWeight (Sum.inr (Sum.inl q) : Qubit n) *
      (if assemble n p (outsideConfig n x y o) D (Sum.inr (Sum.inl q)) then 1 else 0) =
      ∑ q : Outside n x y, if o q then Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun q : Auxiliary n => (Sum.inr (Sum.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y)]
    refine (add_eq_left.mpr ?_).trans ?_
    · apply Finset.sum_eq_zero
      intro q _
      show Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) *
        (if outsideConfig n x y o q.val then 1 else 0) = 0
      rw [MV_cfg_in o q.val q.property]; simp
    · apply Finset.sum_congr rfl
      intro q _
      show Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) *
        (if outsideConfig n x y o q.val then 1 else 0) = _
      rw [MV_cfg_out o q]
      split_ifs <;> ring
  have hz : ∑ q : Auxiliary n, Δ * pinningWeight (Sum.inr (Sum.inl q) : Qubit n) *
      (if assemble n p (fun _ => false) D (Sum.inr (Sum.inl q)) then (1:ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro q _; simp [assemble]
  rw [haux, hz]
  conv_rhs => rw [add_zero, add_right_comm]
  rfl

theorem MV_compress {n : ℕ} (Ω Δ : ℝ) (D : Database n) (x y : Address n) (p p' : PortBasis n)
    (o o' : OutsideBasis n x y) :
    sectorHamiltonian n Ω Δ D (p, outsideConfig n x y o) (p', outsideConfig n x y o') =
      (if p = p' then (outsideH n Ω D x y + outsideP n Δ x y) o o' else 0) +
      (if (p, o) = (p', o') then MVc n Δ D p else 0) := by
  show physicalHamiltonian n Ω Δ (assemble n p (outsideConfig n x y o) D)
    (assemble n p' (outsideConfig n x y o') D) = _
  unfold physicalHamiltonian
  rw [Matrix.add_apply, MV_ham_Q Ω x D p p' _ _ (MV_cfg_vac o).1 (MV_cfg_vac o').1,
    MV_pinning_eq, Matrix.diagonal_apply, Matrix.add_apply]
  have hH : hamiltonian n Ω (assemble n (fun _ => false) (outsideConfig n x y o) D)
      (assemble n (fun _ => false) (outsideConfig n x y o') D) = outsideH n Ω D x y o o' := rfl
  rw [hH]
  by_cases hp : p = p'
  · subst hp
    by_cases ho : o = o'
    · subst ho
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, MV_ER_split]
      unfold outsideP MVc
      rw [if_pos rfl]
      push_cast
      have : ∑ q : Outside n x y, ((if o q then Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n)
          else 0 : ℝ) : ℂ) = ∑ q : Outside n x y,
          if o q then (Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) : ℂ) else 0 := by
        apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp
      rw [this]; ring
    · have hne : assemble n p (outsideConfig n x y o) D ≠ assemble n p (outsideConfig n x y o') D := by
        intro h
        apply ho
        have := congrArg (MVres n x y) (MV_asm_inj h).2
        rwa [MV_res_cfg, MV_res_cfg] at this
      rw [if_neg hne, if_neg (fun h => ho (Prod.mk.inj h).2)]
      unfold outsideP
      rw [if_neg ho]
      simp
  · have hne : assemble n p (outsideConfig n x y o) D ≠ assemble n p' (outsideConfig n x y o') D :=
      fun h => hp (MV_asm_inj h).1
    rw [if_neg hne, if_neg hp, if_neg hp, if_neg (fun h => hp (Prod.mk.inj h).1)]
    try ring

def MVW (n : ℕ) (x y : Address n) : Matrix (Sector n) (PortBasis n × OutsideBasis n x y) ℂ :=
  Matrix.of fun i t => if i = (t.1, outsideConfig n x y t.2) then 1 else 0

theorem MVW_WAW {n : ℕ} {x y : Address n} (A : Op (Sector n)) (t t' : PortBasis n × OutsideBasis n x y) :
    ((MVW n x y)ᴴ * A * MVW n x y) t t' = A (t.1, outsideConfig n x y t.2) (t'.1, outsideConfig n x y t'.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MVW, Matrix.of_apply, MV_star01, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem MVW_WW {n : ℕ} {x y : Address n} : (MVW n x y)ᴴ * MVW n x y = 1 := by
  ext t t'
  have h := MVW_WAW (x := x) (y := y) (1 : Op (Sector n)) t t'
  rw [Matrix.mul_one] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  have h1 := (Prod.mk.inj h).1
  have h2 := congrArg (MVres n x y) (Prod.mk.inj h).2
  rw [MV_res_cfg, MV_res_cfg] at h2
  exact Prod.ext h1 h2

theorem MVW_right {n : ℕ} {x y : Address n} (A : Op (Sector n)) (i : Sector n)
    (t : PortBasis n × OutsideBasis n x y) :
    (A * MVW n x y) i t = A i (t.1, outsideConfig n x y t.2) := by
  simp only [Matrix.mul_apply, MVW, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem MVW_left {n : ℕ} {x y : Address n}
    (B : Matrix (PortBasis n × OutsideBasis n x y) (PortBasis n × OutsideBasis n x y) ℂ) (i : Sector n)
    (t : PortBasis n × OutsideBasis n x y) :
    (MVW n x y * B) i t = if (MVvA n x i.2 ∧ MVvA n y i.2) then B (i.1, MVres n x y i.2) t else 0 := by
  rw [Matrix.mul_apply]
  simp only [MVW, Matrix.of_apply]
  by_cases hv : MVvA n x i.2 ∧ MVvA n y i.2
  · rw [if_pos hv, Finset.sum_eq_single (i.1, MVres n x y i.2)]
    · have hi : i = (i.1, outsideConfig n x y (MVres n x y i.2)) := Prod.ext rfl (MV_cfg_res _ hv).symm
      dsimp only
      rw [if_pos hi, one_mul]
    · intro s _ hs
      rw [if_neg, zero_mul]
      intro h
      apply hs
      obtain ⟨p, o⟩ := s
      subst h
      simp [MV_res_cfg]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro s _
    rw [if_neg, zero_mul]
    intro h
    apply hv
    subst h
    exact MV_cfg_vac _



theorem MV_main (n : ℕ) (Ω Δ β : ℝ) (D : Database n) (x y : Address n) :
    ∃ ω : Op (OutsideBasis n x y),
      Matrix.diagonal (fun a : AuxBasis n => if MVvA n x a then (1:ℂ) else 0) * thermalAux n Ω Δ β D *
        Matrix.diagonal (fun a : AuxBasis n => if MVvA n y a then (1:ℂ) else 0) =
        (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose ∧
      ω * (outsideH n Ω D x y + outsideP n Δ x y) = (outsideH n Ω D x y + outsideP n Δ x y) * ω := by
  have hGz : ∀ (z : Address n) (i j : Sector n), gibbs n Ω Δ β D i j ≠ 0 →
      (MVvA n z i.2 ↔ MVvA n z j.2) := by
    intro z
    apply MV_comm_entry (fun i : Sector n => MVvA n z i.2)
    exact MV_gibbs_comm _ (sectorHamiltonian n Ω Δ D) _
      (MV_entry_comm _ _ (MV_K_P Ω Δ D z))
  have hρ : ∀ (z : Address n) (a a' : AuxBasis n), thermalAux n Ω Δ β D a a' ≠ 0 →
      (MVvA n z a ↔ MVvA n z a') := by
    intro z a a' h
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hGz z (p, a) (p, a') hp
  refine ⟨Matrix.of fun o o' => thermalAux n Ω Δ β D (outsideConfig n x y o) (outsideConfig n x y o'),
    ?_, ?_⟩
  · ext a a'
    rw [MV_EωE, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply]
    by_cases hA : (MVvA n x a ∧ MVvA n y a) ∧ (MVvA n x a' ∧ MVvA n y a')
    · rw [if_pos hA, MV_cfg_res a hA.1, MV_cfg_res a' hA.2, if_pos hA.1.1, if_pos hA.2.2]; ring
    · rw [if_neg hA]
      by_cases h0 : thermalAux n Ω Δ β D a a' = 0
      · rw [h0]; ring
      have hx := hρ x a a' h0
      have hy := hρ y a a' h0
      by_cases h1 : MVvA n x a
      · by_cases h2 : MVvA n y a'
        · exact absurd ⟨⟨h1, hy.2 h2⟩, ⟨hx.1 h1, h2⟩⟩ hA
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
  · let L : Matrix (PortBasis n × OutsideBasis n x y) (PortBasis n × OutsideBasis n x y) ℂ :=
      Matrix.of fun t t' => if t.1 = t'.1 then (outsideH n Ω D x y + outsideP n Δ x y) t.2 t'.2 else 0
    let M : Matrix (PortBasis n × OutsideBasis n x y) (PortBasis n × OutsideBasis n x y) ℂ :=
      L + Matrix.diagonal (fun t => MVc n Δ D t.1)
    have hKW : sectorHamiltonian n Ω Δ D * MVW n x y = MVW n x y * M := by
      ext i t
      rw [MVW_right, MVW_left]
      by_cases hv : MVvA n x i.2 ∧ MVvA n y i.2
      · rw [if_pos hv]
        have hi : i = (i.1, outsideConfig n x y (MVres n x y i.2)) :=
          Prod.ext rfl (MV_cfg_res _ hv).symm
        conv_lhs => rw [hi]
        rw [MV_compress]
        simp only [M, L, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
      · rw [if_neg hv]
        by_contra h
        apply hv
        have hx := MV_K_P Ω Δ D x _ _ h
        have hy := MV_K_P Ω Δ D y _ _ h
        exact ⟨hx.2 (MV_cfg_vac t.2).1, hy.2 (MV_cfg_vac t.2).2⟩
    have hLM : Commute L M := by
      apply Commute.add_right (Commute.refl L)
      ext t t'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : t.1 = t'.1
      · simp only [L, Matrix.of_apply, h]; ring
      · simp only [L, Matrix.of_apply, if_neg h]; ring
    have hLX : Commute L ((MVW n x y)ᴴ * gibbs n Ω Δ β D * MVW n x y) :=
      MV_gibbs_comm2 (sectorHamiltonian n Ω Δ D) (MVW n x y) M L _ hKW MVW_WW hLM
    have hω : (Matrix.of fun o o' => thermalAux n Ω Δ β D (outsideConfig n x y o) (outsideConfig n x y o') :
        Op (OutsideBasis n x y)) =
        WildeQIT.partialTraceLeft ((MVW n x y)ᴴ * gibbs n Ω Δ β D * MVW n x y) := by
      ext o o'
      simp only [WildeQIT.partialTraceLeft, Matrix.of_apply, MVW_WAW]
      rfl
    rw [hω]
    exact MV_ptl_comm _ _ L (fun _ _ => rfl) hLX

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device
local instance MVtopDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance MVtopDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) :
    ∃ ω : Op (OutsideBasis n x y),
      Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
          then (1:ℂ) else 0) * thermalAux n Ω Δ β D *
        Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n y → a q = false
          then (1:ℂ) else 0) =
        (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose ∧
      ω * (outsideH n Ω D x y + outsideP n Δ x y) = (outsideH n Ω D x y + outsideP n Δ x y) * ω := by
  obtain ⟨ω, h1, h2⟩ := MV_main n Ω Δ β D x y
  refine ⟨ω, ?_, h2⟩
  have e1 : (fun a : AuxBasis n => if MVvA n x a then (1:ℂ) else 0) = (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
          then (1:ℂ) else 0) := funext fun a => if_congr Iff.rfl rfl rfl
  have e2 : (fun a : AuxBasis n => if MVvA n y a then (1:ℂ) else 0) = (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n y → a q = false
          then (1:ℂ) else 0) := funext fun a => if_congr Iff.rfl rfl rfl
  rw [← e1, ← e2, h1]
