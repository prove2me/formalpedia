-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_logical_scans
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T13:35:27.154142+00:00
-- url     : https://prove2.me/submissions/2427b1a9-eec6-4fb2-b11d-d15ccde1c510

import Theorems.hex_32.hex_91.Thm_CatalanHashing_Dynamic_graveyard_routed_searches
import Theorems.hex_08.hex_6e.Thm_CatalanHashing_Dynamic_resident_fingerprint_collisions

open CatalanHashing.Dynamic CatalanHashing.Dynamic.BufferedRows
open CatalanHashing.Dynamic.WindowRouting MeasureTheory
open scoped NNReal ENNReal

namespace LogicalRouting

variable {w : ℕ}

private def value (r : Overlay w) (k : Key w) : Answer w :=
  (r.inserted k).or (if k ∈ r.deleted then none else r.base.lookup k)

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem absent (s : LiveSet w) (k : Key w) (h : k ∉ keys s) : s.lookup k = none := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [keys] at h
    rw [lookup_cons,if_neg (Ne.symm h.1)]
    exact ih (by simpa [keys] using h.2)

private theorem routed_value (r : Overlay w) (h f : Key w → ℕ) (k : Key w) :
    routed r h f k = value r k := by
  classical
  unfold routed value
  dsimp only
  apply congrArg ((r.inserted k).or ·)
  split
  next yes =>
    obtain ⟨clear,z,hz,dead,hh,hf⟩ := yes
    by_cases hk : k ∈ keys r.base
    · have eq := clear z hz k hk hh rfl hf
      simp [eq ▸ dead]
    · simp [absent _ _ hk]
  next => rfl

private theorem lookup_insert (s : LiveSet w) (k : Key w) (v : Value w) (j : Key w)
    (ha : s.lookup k = none) :
    (s.step (.insert k v)).lookup j = if j=k then some v else s.lookup j := by
  induction s with
  | nil =>
    change LiveSet.lookup [(k,v)] j = _
    by_cases h : j=k <;> simp [LiveSet.lookup,h,Ne.symm]
  | cons p s ih =>
    have hp : p.1 ≠ k := by intro eq; simp [lookup_cons,eq] at ha
    have hs : LiveSet.lookup s k = none := by simpa only [lookup_cons,if_neg hp] using ha
    change LiveSet.lookup (p :: LiveSet.step s (.insert k v)) j = _
    rw [lookup_cons,lookup_cons,ih hs]
    by_cases h : p.1=j <;> by_cases hj : j=k <;> simp_all

private theorem lookup_delete (s : LiveSet w) (k j : Key w) :
    (s.step (.delete k)).lookup j = if j=k then none else s.lookup j := by
  induction s with
  | nil => simp [LiveSet.step,LiveSet.lookup]
  | cons p s ih =>
    by_cases h : p.1=k
    · have drop : LiveSet.step (p::s) (.delete k) = LiveSet.step s (.delete k) := by simp [LiveSet.step,h]
      rw [drop, ih, lookup_cons]
      by_cases hj : j=k
      · simp [hj]
      · simp [hj,h,Ne.symm hj]
    · have keep : LiveSet.step (p::s) (.delete k) = p :: LiveSet.step s (.delete k) := by simp [LiveSet.step,h]
      rw [keep, lookup_cons, ih, lookup_cons]
      by_cases hj : j=k <;> by_cases hp : p.1=j <;> simp_all

private theorem simulate (r : Overlay w) (s : LiveSet w) (eq : ∀ k, value r k = s.lookup k)
    (op : Op w) (ha : OpAdmissible s op) (j : Key w) :
    value (ordinary r op) j = (s.step op).lookup j := by
  cases op with
  | query => exact eq j
  | insert k v =>
    rw [lookup_insert _ _ _ _ ha]
    by_cases h : j=k
    · simp [h,ordinary,value]
    · by_cases hd : j ∈ r.deleted <;> simpa [value,ordinary,h,hd] using eq j
  | delete k =>
    rw [lookup_delete]
    by_cases h : j=k
    · simp [h,ordinary,value]
    · by_cases hd : j ∈ r.deleted <;> simpa [ordinary,value,h,hd] using eq j

private theorem fresh_value (s : LiveSet w) (k : Key w) :
    value (fresh s) k = s.lookup k := by simp [fresh,value]

private theorem state_spec {N : ℕ} {ε : ℝ} (he : 0 < ε) (σ : List (Op w))
    (hv : Valid N ε σ) (T n : ℕ) (hn : n ≤ σ.length) :
    (∀ k, value (stateAt T σ n) k = (liveBefore σ n).lookup k) ∧
    (stateAt T σ n).base.volume ≤ N := by
  induction n with
  | zero => exact ⟨fresh_value [],Nat.zero_le _⟩
  | succ i ih =>
    have hi : i < σ.length := by omega
    obtain ⟨hval,hsize⟩ := ih hi.le
    have next : liveBefore σ (i+1) = (liveBefore σ i).step σ[i] := by
      rw [liveBefore,List.take_succ_eq_append_getElem hi,List.foldl_append]
      rfl
    rw [stateAt, List.getElem?_eq_getElem hi]
    dsimp only
    split
    · refine ⟨fun k => next ▸ simulate _ _ hval _ (hv i hi).1 k, ?_⟩
      cases σ[i] <;> exact hsize
    · refine ⟨fresh_value _, ?_⟩
      have upper : (1-ε)*(N:ℝ) ≤ N := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      exact_mod_cast (hv i hi).2.trans upper

private theorem key_count (s : LiveSet w) : (keys s).card ≤ s.volume := by
  have len : s.length ≤ s.volume := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      have hp := List.length_pos_iff.mpr p.1.property
      simp only [LiveSet.volume, List.map_cons,List.sum_cons,itemLength,List.length_cons] at ih ⊢
      omega
  exact (List.toFinset_card_le _).trans (by simpa using len)

/-- From home zero a full traversal of the static lane and of the four
auxiliary lanes covers every slot, irrespective of the decision tree. -/
private theorem full_cover {G S : ℕ} (hS : 0 < S) (X : Finset (Fin (slots G S))) :
    Covered G S 0 (G*S) G X := by
  intro x _
  let row := x.val/(S+4)
  let pos := x.val%(S+4)
  have hr : row < G := (Nat.div_lt_iff_lt_mul (by omega : 0<S+4)).mpr x.isLt
  have hp : pos < S+4 := Nat.mod_lt _ (by omega)
  have split : x.val = row*(S+4)+pos := by
    simpa [row,pos,Nat.mul_comm] using (Nat.div_add_mod x.val (S+4)).symm
  by_cases static : pos < S
  · left
    refine ⟨row*S+pos,?_,?_⟩
    · have hh := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at hh
      omega
    · have div : (row*S+pos)/S = row := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt static, Nat.zero_add]
      have addr : mainPos S (0+(row*S+pos)) = x.val := by
        simp only [zero_add,mainPos,div]
        rw [split]; ring
      rw [addr, Nat.mod_eq_of_lt x.isLt]
  · right
    let lane : Fin 4 := ⟨pos-S,by omega⟩
    refine ⟨row,hr,lane,?_⟩
    have addr : sidePos S (0/S+row) lane = x.val := by
      simp only [sidePos,Nat.zero_div,zero_add,lane]
      rw [split]; omega
    rw [addr,Nat.mod_eq_of_lt x.isLt]

private theorem budget_one {ε δ : ℝ} (he : 0 < ε) (half : ε < 1/2) (hd : 0 < δ)
    (s : LiveSet w) (op : Op w) (ok : OpAdmissible s op) : 1 ≤ budget ε δ s op := by
  have item (k : Key w) (v : Value w) : (1 : ℝ) ≤ itemLength k v := by
    have hk := List.length_pos_iff.mpr k.property
    exact_mod_cast (show 1 ≤ k.val.length + v.length by omega)
  have update (k : Key w) (v : Value w) :
      (1 : ℝ) ≤ itemLength k v * logC (itemLength k v) ^ (1+δ) :=
    one_le_mul_of_one_le_of_one_le (item k v) (Real.one_le_rpow (le_max_left _ _) (by linarith))
  apply le_trans (b := 1 / ε) ((le_div_iff₀ he).mpr (by linarith))
  cases op with
  | insert k v => exact div_le_div_of_nonneg_right (update k v) he.le
  | delete k =>
    cases h : s.lookup k with
    | none => simp [OpAdmissible,h] at ok
    | some v => simpa [budget,h] using div_le_div_of_nonneg_right (update k v) he.le
  | query k =>
    cases h : s.lookup k with
    | none => simp [budget,h]
    | some v => simpa [budget,h] using div_le_div_of_nonneg_right (item k v) he.le

private theorem repair {G S N L b : ℕ} {ε δ : ℝ} (hN : 1 ≤ N) (hL : 4096 ≤ L)
    (he : 0 < ε) (half : ε < 1/2) (large : (L:ℝ) < ε*N) (hd : 0 < δ)
    (hG : 0 < G) (hS : 0 < S) (cap : slots G S ≤ N)
    (D : Dictionary (slots G S) w b) (σ : List (Op w)) (hv : Valid N ε σ)
    (I : Finset (Fin σ.length)) (A : ℝ≥0) (T : ℕ)
    (a u : Fin σ.length → Omega w → ℕ)
    (covers : ∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, ω ∉ bad N (keys (stateAt T σ i.val).base) →
      ∃ t < G*S, Covered G S t (a i ω) (u i ω) (touchedAt D σ ω i))
    (estimate : (∫⁻ ω, ∑ i ∈ I, (goodCharge N (keys (stateAt T σ i.val).base) ω
          (a i ω+1+⌈1/ε⌉₊*(u i ω+1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
        (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])) :
    ∃ a' u' : Fin σ.length → Omega w → ℕ,
      (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, ∃ t < G*S,
        Covered G S t (a' i ω) (u' i ω) (touchedAt D σ ω i)) ∧
      (∫⁻ ω, ∑ i ∈ I, ((a' i ω+1+⌈1/ε⌉₊*(u' i ω+1) : ℕ) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
        ((A+4 : ℝ≥0) : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  classical
  let μ := omegaMeasure w
  let E (i : Fin σ.length) := bad N (keys (stateAt T σ i.val).base)
  let H := ⌈1/ε⌉₊
  let W := G*S+1+H*(G+1)
  let extra (i : Fin σ.length) := (E i).indicator (fun _ : Omega w => (W : ℝ≥0∞))
  let clean (i : Fin σ.length) (ω : Omega w) : ℝ≥0∞ :=
    goodCharge N (keys (stateAt T σ i.val).base) ω (a i ω+1+H*(u i ω+1))
  let B (i : Fin σ.length) := ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])
  have eb (i : Fin σ.length) : MeasurableSet (E i) ∧ μ (E i) ≤ ENNReal.ofReal (1/(N:ℝ)^2) :=
    resident_fingerprint_collisions N hN _ ((key_count _).trans (state_spec he σ hv T i i.isLt.le).2)
  have nr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlr : (4096:ℝ) ≤ L := by exact_mod_cast hL
  have hn : H ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ he).mpr (by linarith))
  have main_size : G*S ≤ N := by unfold slots at cap; nlinarith
  have groups : G ≤ N := by
    exact (by simpa using (Nat.mul_le_mul_left G hS) : G ≤ G*S).trans main_size
  have full_size : W ≤ 4*N^2 := by
    dsimp [W]
    have prod := Nat.mul_le_mul hn (Nat.add_le_add_right groups 1)
    nlinarith only [main_size,prod,Nat.mul_le_mul_left N hN,Nat.pow_le_pow_left hN 2]
  have four (i : Fin σ.length) : (∫⁻ ω, extra i ω ∂μ) ≤ 4 := by
    rw [show (∫⁻ ω, extra i ω ∂μ) = (W : ℝ≥0∞) * μ (E i) from lintegral_indicator_const (eb i).1 _]
    calc
      _ ≤ ENNReal.ofReal (4*(N:ℝ)^2) * ENNReal.ofReal (1/(N:ℝ)^2) := by
        apply mul_le_mul' _ (eb i).2
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        exact_mod_cast full_size
      _ = 4 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have eq : 4*(N:ℝ)^2*(1/(N:ℝ)^2) = 4 := by field_simp
        rw [eq]; norm_num
  have em (i : Fin σ.length) : Measurable (extra i) := measurable_const.indicator (eb i).1
  let a' (i : Fin σ.length) (ω : Omega w) := if ω ∈ E i then G*S else a i ω
  let u' (i : Fin σ.length) (ω : Omega w) := if ω ∈ E i then G else u i ω
  refine ⟨a',u',?_,?_⟩
  · filter_upwards [covers] with ω hc i hi
    by_cases hb : ω ∈ E i
    · exact ⟨0,Nat.mul_pos hG hS,by simpa [a',u',hb] using full_cover hS (touchedAt D σ ω i)⟩
    · simpa [a',u',hb] using hc i hi hb
  · have decomp (ω : Omega w) : (∑ i ∈ I, ((a' i ω+1+H*(u' i ω+1) : ℕ) : ℝ≥0∞)) =
        (∑ i ∈ I, clean i ω) + ∑ i ∈ I, extra i ω := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hb : ω ∈ E i
      · have raw : ω ∈ bad N (keys (stateAt T σ i.val).base) := hb
        simp [a',u',hb,extra,clean,goodCharge,raw,W]
      · have raw : ω ∉ bad N (keys (stateAt T σ i.val).base) := hb
        simp [a',u',hb,extra,clean,goodCharge,raw,W]
    have ebudget (i : Fin σ.length) : (1 : ℝ≥0∞) ≤ B i := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (budget_one he half hd _ _ (hv i i.isLt).1)
    change (∫⁻ ω, ∑ i ∈ I, ((a' i ω+1+H*(u' i ω+1) : ℕ) : ℝ≥0∞) ∂μ) ≤ _
    simp_rw [decomp]
    rw [lintegral_add_right _ (I.measurable_fun_sum (fun i _ => em i)), lintegral_finsetSum I (fun i _ => em i)]
    calc
      _ ≤ (A : ℝ≥0∞) * (∑ i ∈ I, B i) + ∑ i ∈ I, 4 * B i := by
        apply add_le_add estimate
        apply Finset.sum_le_sum
        intro i _
        exact (four i).trans (by simpa using mul_le_mul_of_nonneg_left (ebudget i) (show (0:ℝ≥0∞) ≤ 4 from bot_le))
      _ = _ := by rw [← Finset.mul_sum,← add_mul]; simp [B]

end LogicalRouting

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, (∃ k : ℕ, G = 2^k) → 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ D : Dictionary (slots G S) w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, ∀ B : Finset (Fin (slots G S)),
              MeasurableSet {ω | touchedAt D σ ω i = B}) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, ∃ t < G*S,
                  Covered G S t (a i ω) (u i ω) (touchedAt D σ ω i)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (((a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1) : ℕ)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hd
  obtain ⟨A,L,cw,b,cg,hL,build⟩ := graveyard_routed_searches δ hd
  refine ⟨A+4,L,cw,b,cg,hL,?_⟩
  intro N hN ε he half large w hw G S pow2 hS low high cap slack
  obtain ⟨D,space,run⟩ := build N hN ε he half large w hw G S pow2 hS low high cap slack
  refine ⟨D,space,?_⟩
  intro σ hv
  obtain ⟨meas,answers,windows⟩ := run σ hv
  let T := ⌈ε*N/L⌉₊
  refine ⟨meas,?_,?_⟩
  · filter_upwards [answers] with ω routed_answers
    intro i hi k query
    have out := routed_answers ⟨i,hi⟩ k query
    rw [LogicalRouting.routed_value] at out
    exact out.trans (congrArg some ((LogicalRouting.state_spec he σ hv T i hi.le).1 k))
  · intro e I volume
    obtain ⟨a,u,covers,estimate⟩ := windows e volume
    have pos : 0 < G := by obtain ⟨j,rfl⟩ := pow2; positivity
    exact LogicalRouting.repair hN hL he half large hd pos hS cap D σ hv I A T a u covers estimate
