-- Prove2me | solution 1 for DynStrings.Supplement.fusion_search_tree_lookup
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T08:42:07.328282+00:00
-- url     : https://prove2.me/submissions/1985306d-d77f-40e8-b60a-640af697da21

import Definitions.hex_07.hex_ff.Def_DynStrings_Supplement_FusionSearchTree

namespace DynStrings.Supplement.FusionFields

theorem pack_bound (width : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ (width * xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hb : 0 < 2 ^ width := by positivity
    have hx := h x (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [pack, List.length_cons, Nat.mul_succ, pow_add]
    have hp : 2 ^ width * (pack width xs + 1) ≤ 2 ^ width * 2 ^ (width * xs.length) :=
      Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, mul_one] at hp
    rw [Nat.mul_comm (2 ^ (width * xs.length))]
    omega

private theorem pack_replicate (width rows x : ℕ) :
    pack width (List.replicate rows x) = x * ones width rows := by
  induction rows with
  | zero => simp [ones, pack]
  | succ r ih =>
    simp only [List.replicate_succ, pack, ih]
    change 2 ^ width * (x * ones width r) + x = x * (2 ^ width * ones width r + 1)
    ring

theorem pack_testBit (width : ℕ) (xs : List ℕ)
    (hbounded : ∀ x ∈ xs, x < 2 ^ width) (i j : ℕ) (hj : j < width) :
    (pack width xs).testBit (width * i + j) = (xs[i]?.getD 0).testBit j := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := hbounded x (by simp)
    cases i with
    | zero =>
      simp only [pack, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some,
        Nat.testBit_two_pow_mul_add _ hx, if_pos hj]
    | succ i =>
      have hpos : ¬ width * (i + 1) + j < width := by rw [Nat.mul_succ]; omega
      have hsub : width * (i + 1) + j - width = width * i + j := by rw [Nat.mul_succ]; omega
      simp only [pack, List.getElem?_cons_succ, Nat.testBit_two_pow_mul_add _ hx, if_neg hpos, hsub]
      exact ih (fun a ha => hbounded a (List.mem_cons_of_mem _ ha)) i

private theorem pack_congr₂ (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (op : ℕ → ℕ → ℕ) (bitop : Bool → Bool → Bool)
    (hzero : bitop false false = false)
    (hbit : ∀ a b i, (op a b).testBit i = bitop (a.testBit i) (b.testBit i))
    (hx : ∀ x ∈ xs, x < 2 ^ width) (hy : ∀ y ∈ ys, y < 2 ^ width)
    (hxy : ∀ x ∈ xs.zipWith op ys, x < 2 ^ width) :
    op (pack width xs) (pack width ys) = pack width (xs.zipWith op ys) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hj : j < width := Nat.mod_lt _ hw
  have hk : k = width * i + j := by
    dsimp [i, j]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hk, hbit, pack_testBit _ _ hx i j hj, pack_testBit _ _ hy i j hj,
    pack_testBit _ _ hxy i j hj]
  by_cases hi : i < xs.length
  · have hi' : i < ys.length := hl ▸ hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map₂_some_some, Option.getD_some, hbit]
  · have hi' : ys.length ≤ i := hl ▸ Nat.le_of_not_gt hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none hi', Option.map₂_none_left, Option.getD_none, Nat.zero_testBit, hzero]

private theorem mem_zip_values {α β γ : Type*} {op : α → β → γ}
    {xs : List α} {ys : List β} {v : γ} (h : v ∈ xs.zipWith op ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, v = op x y := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | hm
      · exact ⟨x, by simp, y, by simp, he⟩
      · obtain ⟨u, hu, t, ht, he⟩ := ih hm
        exact ⟨u, List.mem_cons_of_mem _ hu, t, List.mem_cons_of_mem _ ht, he⟩

theorem pack_and (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs &&& pack width ys = pack width (xs.zipWith (· &&& ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· &&& ·) (· && ·) rfl Nat.testBit_and hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.and_lt_two_pow x (hy y hy')

theorem pack_xor (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs ^^^ pack width ys = pack width (xs.zipWith (· ^^^ ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· ^^^ ·) Bool.xor rfl Nat.testBit_xor hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.xor_lt_two_pow (hx x hx') (hy y hy')

private theorem pack_add_same (width x y : ℕ) (xs ys : List ℕ) :
    pack width (x :: xs) + pack width (y :: ys) =
    2 ^ width * (pack width xs + pack width ys) + (x + y) := by
  simp only [pack]
  ring

theorem pack_add (width : ℕ) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    pack width xs + pack width ys = pack width (xs.zipWith (· + ·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      rw [pack_add_same, h]
      rfl

private theorem pack_sub_add (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width (xs.zipWith (· - ·) ys) + pack width ys = pack width xs := by
  induction h with
  | nil => simp [pack]
  | cons hxy hrest ih =>
    rw [List.zipWith_cons_cons, pack_add_same, ih, Nat.sub_add_cancel hxy]
    rfl

theorem pack_sub (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width xs - pack width ys = pack width (xs.zipWith (· - ·) ys) := by
  have hh := pack_sub_add width h
  omega

private theorem zip_const_left {α β γ : Type*} (x : α) (ys : List β) (op : α → β → γ) :
    (List.replicate ys.length x).zipWith op ys = ys.map (op x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zip_const_right {α β γ : Type*} (xs : List α) (y : β) (op : α → β → γ) :
    xs.zipWith op (List.replicate xs.length y) = xs.map (fun x => op x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem pack_add_const (r : ℕ) (xs : List ℕ) (u : ℕ) :
    pack r xs + pack r (List.replicate xs.length u) = pack r (xs.map (· + u)) := by
  rw [pack_add _ _ _ (by simp), zip_const_right]

private theorem pack_sub_const (r : ℕ) (xs : List ℕ) (u : ℕ) (h : ∀ x ∈ xs, u ≤ x) :
    pack r xs - pack r (List.replicate xs.length u) = pack r (xs.map (· - u)) := by
  have hp : List.Forall₂ (· ≥ ·) xs (List.replicate xs.length u) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  rw [pack_sub _ hp, zip_const_right]

private theorem highBit_lt (width : ℕ) (hw : 0 < width) : 2 ^ (width - 1) < 2 ^ width :=
  Nat.pow_lt_pow_right (by decide) (by omega)

private theorem width_double (width : ℕ) (hw : 0 < width) :
    2 ^ width = 2 * 2 ^ (width - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hw]

private theorem isolate_guard (s a : ℕ) :
    (a ^^^ 2 ^ s) &&& 2 ^ s = if a.testBit s then 0 else 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : s = i
  · subst i
    cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_self]
  · cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_of_ne hi]

private theorem packed_isolate_guard (width : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hx : ∀ a ∈ xs, a < 2 ^ width) :
    ((pack width xs ^^^ guards width xs.length) &&& guards width xs.length) =
      pack width (xs.map fun x => if x.testBit (width - 1) then 0 else 2 ^ (width - 1)) := by
  let H := 2 ^ (width - 1)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hr : ∀ y ∈ List.replicate xs.length H, y < 2 ^ width := by
    simpa using fun _ => hH
  have hxor : ∀ z ∈ xs.map (fun x => x ^^^ H), z < 2 ^ width := by
    intro a ha
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp ha
    exact Nat.xor_lt_two_pow (hx x h) hH
  change (pack width xs ^^^ pack width (List.replicate xs.length H)) &&&
      pack width (List.replicate xs.length H) = _
  rw [pack_xor width hw _ _ (by simp) hx hr, zip_const_right]
  rw [pack_and width hw _ _ (by simp) hxor hr]
  rw [show xs.length = (xs.map (· ^^^ H)).length by simp, zip_const_right, List.map_map]
  apply congrArg (pack width)
  apply List.map_congr_left
  intro x _
  exact isolate_guard _ _

private theorem bound_diff (s query branch care : ℕ) (hc : care < 2 ^ s) :
    (query ^^^ branch) &&& care < 2 ^ s := Nat.and_lt_two_pow _ hc

/-- The arithmetic produces one guard bit for precisely the rows whose
cared-for bits match. The subtraction is fieldwise because the guards
prevent a borrow across a field boundary. -/
theorem match_mask (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g =
      pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1) else 0) cs) := by
  let H := 2 ^ (width - 1)
  let f := fun b c => (query ^^^ b) &&& c
  let diffs := bs.zipWith f cs
  have hdiff : ∀ u ∈ diffs, u < H := by
    intro u hu
    obtain ⟨b, _, c, hh, rfl⟩ := mem_zip_values hu
    exact bound_diff _ _ _ _ (hc c hh)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hlen : diffs.length = bs.length := by simp [diffs, hl]
  have hdbl : 2 ^ width = 2 * H := width_double width hw
  have hfull : (query * ones width bs.length ^^^ pack width bs) &&& pack width cs = pack width diffs := by
    rw [← pack_replicate, pack_xor width hw _ _ (by simp)]
    · rw [zip_const_left, pack_and width hw _ _ (by simpa using hl)]
      · rw [List.zipWith_map_left]
      · intro z hz
        obtain ⟨b, hh, rfl⟩ := List.mem_map.mp hz
        exact (Nat.xor_lt_two_pow hq (hb b hh)).trans hH
      · exact fun z hz => (hc z hz).trans hH
    · simp only [List.mem_replicate]
      intro z hz
      exact hz.2 ▸ hq.trans hH
    · exact fun z hz => (hb z hz).trans hH
  have hguard : pack width diffs + guards width bs.length =
      pack width (diffs.map (· + H)) := by
    rw [← hlen]
    exact pack_add_const width diffs H
  have hsub : pack width (diffs.map (· + H)) - ones width bs.length =
      pack width (diffs.map (fun u => u + H - 1)) := by
    rw [← hlen]
    have hlength : (diffs.map (· + H)).length = diffs.length := by simp
    unfold ones
    rw [← hlength, pack_sub_const]
    · simp only [List.map_map, Function.comp_def]
    · intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      have hpos : 0 < H := by dsimp [H]; positivity
      omega
  have hbound : ∀ u ∈ diffs.map (fun u => u + H - 1), u < 2 ^ width := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    have hx' := hdiff x hx
    rw [hdbl]
    omega
  have hflag (u : ℕ) (hu : u < H) :
      (if (u + H - 1).testBit (width - 1) then 0 else H) = if u = 0 then H else 0 := by
    by_cases hz : u = 0
    · subst u
      simp [H]
    · have eq : u + H - 1 = 2 ^ (width - 1) + (u - 1) := by omega
      rw [eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show u - 1 < H by omega)]
      simp [hz]
  dsimp only
  rw [hfull, hguard, hsub]
  have hlen' : (diffs.map (fun u => u + H - 1)).length = bs.length := by simp [hlen]
  rw [← hlen', packed_isolate_guard width hw _ hbound, List.map_map]
  simp only [Function.comp_def]
  have hmap : List.map (fun x => if (x + H - 1).testBit (width - 1) then 0 else H) diffs =
      List.map (fun x => if x = 0 then H else 0) diffs :=
    List.map_congr_left fun u hu => hflag u (hdiff u hu)
  rw [hmap]
  simp [diffs, f, H, rowMatches, List.map_zipWith] <;> rfl

/-- The comparison mask is valid before any sortedness assumption.
Each row has its guard bit set exactly when that row is below the query. -/
theorem rank_mask (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) =
      pack width (xs.map fun x => if x < query then 2 ^ (width - 1) else 0) := by
  let H := 2 ^ (width - 1)
  let values := xs.map fun u => u + H - query
  have hmul : ∀ u ∈ xs.map (· + H), query ≤ u := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    omega
  have hraw : guards width xs.length + pack width xs - query * ones width xs.length =
      pack width values := by
    rw [← pack_replicate, Nat.add_comm, guards, pack_add_const]
    rw [show xs.length = (xs.map (· + H)).length by simp, pack_sub_const _ _ _ hmul]
    simp only [values, List.map_map, Function.comp_def]
  have hbound : ∀ u ∈ values, u < 2 ^ width := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    rw [width_double width hw]
    have h₁ := hx x h
    omega
  have htest (x : ℕ) (h : x < H) :
      (if (x + H - query).testBit (width - 1) then 0 else H) =
        if x < query then H else 0 := by
    by_cases hxq : x < query
    · have hlt : x + H - query < H := by omega
      simp [Nat.testBit_lt_two_pow hlt, hxq]
    · have he : x + H - query = 2 ^ (width - 1) + (x - query) := by omega
      have hlt : x - query < H := by omega
      rw [he, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [hxq]
  dsimp only
  rw [hraw, show xs.length = values.length by simp [values],
    packed_isolate_guard width hw _ hbound]
  rw [show values = xs.map (fun u => u + H - query) by rfl, List.map_map]
  apply congrArg (pack width)
  exact List.map_congr_left fun x h => htest x (hx x h)

private def flagWord (width : ℕ) (flags : List Bool) : ℕ :=
  pack width (flags.map fun b => if b then 2 ^ (width - 1) else 0)

private theorem flagWord_bound (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    flagWord width flags < 2 ^ (width * flags.length) := by
  unfold flagWord
  have h : ∀ x ∈ flags.map (fun b => if b then 2 ^ (width - 1) else 0), x < 2 ^ width := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  simpa only [List.length_map] using pack_bound width _ h

private theorem flagWord_bit (width : ℕ) (hw : 0 < width) (flags : List Bool) (i j : ℕ)
    (hj : j < width) :
    (flagWord width flags).testBit (width * i + j) =
      ((flags[i]?.getD false) && (decide (j = width - 1))) := by
  unfold flagWord
  rw [pack_testBit]
  · cases hi : flags[i]? with
    | none => simp [List.getElem?_map, hi]
    | some b =>
      cases b <;> simp [List.getElem?_map, hi, Nat.testBit_two_pow, eq_comm]
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  · exact hj

/-- Interpret a word containing only field guards. Zero means that
all flags are clear. A positive answer identifies the last set flag. -/
theorem selectedRow_correct (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    let k := selectedRow width (flagWord width flags)
    k ≤ flags.length ∧ (∀ i, flags[i]? = some true → i < k) ∧
      (0 < k → flags[k - 1]? = some true) := by
  let bits := flagWord width flags
  change selectedRow width bits ≤ flags.length ∧ (∀ i, flags[i]? = some true →
    i < selectedRow width bits) ∧ (0 < selectedRow width bits →
      flags[selectedRow width bits - 1]? = some true)
  by_cases hbits : bits = 0
  · have hk : selectedRow width bits = 0 := if_pos hbits
    rw [hk]
    refine ⟨Nat.zero_le _, ?_, by omega⟩
    intro i hi
    have hh := flagWord_bit width hw flags i (width - 1) (by omega)
    change bits.testBit (width * i + (width - 1)) = _ at hh
    simp [hbits, hi] at hh
  · let i := bits.log2 / width
    let j := bits.log2 % width
    have hj : j < width := Nat.mod_lt _ hw
    have hjoin : width * i + j = bits.log2 := by
      dsimp [i, j]
      rw [Nat.add_comm, Nat.mod_add_div]
    have hmsb := Nat.testBit_log2 hbits
    have hbit := flagWord_bit width hw flags i j hj
    rw [hjoin] at hbit
    change bits.testBit bits.log2 = _ at hbit
    rw [hmsb] at hbit
    have htrue : flags[i]? = some true := by
      cases h : flags[i]? with
      | none => simp [h] at hbit
      | some b =>
        cases b
        · simp [h] at hbit
        · rfl
    have hi : i < flags.length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at htrue
      contradiction
    have hk : selectedRow width bits = i + 1 := by simp [selectedRow, hbits, i]
    rw [hk]
    refine ⟨hi, ?_, fun _ => by simpa using htrue⟩
    intro l hl
    by_contra! hli
    have hh := flagWord_bit width hw flags l (width - 1) (by omega)
    have hlt : bits.log2 < width * l + (width - 1) := by
      have hmul := Nat.mul_le_mul_left width hli
      rw [Nat.mul_succ] at hmul
      omega
    have habs : bits.testBit (width * l + (width - 1)) = false :=
      Nat.testBit_lt_two_pow (by
        have := (Nat.log2_lt hbits).mp hlt
        exact this)
    change bits.testBit _ = _ at hh
    simp [habs, hl] at hh

private theorem run_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

set_option maxHeartbeats 850000 in
private theorem finishRows_trace {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program) (base : ℕ) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask))
    (hpc : ∀ n, P[base + n]? = (finishRows base widthReg maskReg)[n]?) :
    let f := run junk P ω ⟨base, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have h₀ : P[base]? = some (.bnz maskReg (base + 3)) := by
    have h := hpc 0
    rw [Nat.add_zero] at h
    exact h
  have h₁ : P[base + 1]? = some (.const 0 0) := hpc 1
  have h₂ : P[base + 2]? = some .halt := hpc 2
  have h₃ : P[base + 3]? = some (.msb 0 maskReg) := hpc 3
  have h₄ : P[base + 4]? = some (.bin .udiv 0 0 widthReg) := hpc 4
  have h₅ : P[base + 5]? = some (.const 7 1) := hpc 5
  have h₆ : P[base + 6]? = some (.bin .add 0 0 7) := hpc 6
  have h₇ : P[base + 7]? = some .halt := hpc 7
  by_cases h : mask = 0
  · simp [run, Function.iterate_succ_apply', step, h₀, h₁, h₂, h, hmMask, Mem.setReg,
      Function.update, selectedRow, Nat.add_assoc]
  · have hw0 : w ≠ 0 := hwords.ne'
    have hzero : (BitVec.ofNat w mask) ≠ 0 := by
      intro he
      have hz := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hmask] at hz
      exact h hz
    have hzero' : BitVec.ofNat w mask ≠ BitVec.ofNat w 0 := hzero
    have hnmod : mask % 2 ^ w ≠ 0 := by rwa [Nat.mod_eq_of_lt hmask]
    have hmsb := (Nat.log2_lt h).mpr hmask
    have hfit : mask.log2 < 2 ^ w := hmsb.trans Nat.lt_two_pow_self
    have hdiv : mask.log2 / width < 2 ^ w := (Nat.div_le_self _ _).trans_lt hfit
    have hquot : BitVec.ofNat w mask.log2 / BitVec.ofNat w width =
        BitVec.ofNat w (mask.log2 / width) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
        Nat.mod_eq_of_lt hwidth, Nat.mod_eq_of_lt hdiv]
    have hsum : BitVec.ofNat w (mask.log2 / width) + 1 =
        BitVec.ofNat w (mask.log2 / width + 1) := by
      rw [BitVec.ofNat_add]
      rfl
    simp [run, Function.iterate_succ_apply', step, h₀, h₃, h₄, h₅, h₆, h₇, hmWidth, hmMask,
      hreg0, hzero, hzero', hnmod, hw0, Mem.setReg, Function.update, Nat.add_assoc, BinOp.eval, selectedRow, hquot,
      hsum, h, Nat.mod_eq_of_lt hmask]
    exact hsum

private theorem finishRows_correct {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (pre : Program) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask)) :
    let f := run junk (pre ++ finishRows pre.length widthReg maskReg) ω ⟨pre.length, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  apply finishRows_trace hwords junk ω _ pre.length m widthReg maskReg width mask
    hreg0 hwidth hmask hmWidth hmMask
  intro n
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def matchFlags (query : ℕ) (bs cs : List ℕ) : List Bool :=
  bs.zipWith (fun b c => decide (rowMatches query b c)) cs

private def rankFlags (query : ℕ) (xs : List ℕ) : List Bool :=
  xs.map fun x => decide (x < query)

private theorem match_mask_flags (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g = flagWord width (matchFlags query bs cs) := by
  simpa [flagWord, matchFlags, List.map_zipWith] using match_mask width query bs cs hw hl hq hb hc

private theorem rank_mask_flags (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) = flagWord width (rankFlags query xs) := by
  simpa [flagWord, rankFlags, List.map_map, Function.comp_def] using rank_mask width query xs hw hq hx

private theorem pack_full_word_bound (w width : ℕ) (xs : List ℕ)
    (hn : width * xs.length ≤ w) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ w :=
  (pack_bound width xs hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)

theorem guard_ones (width count : ℕ) (hw : 0 < width) :
    ones width count ≤ guards width count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    change 2 ^ width * ones width n + 1 ≤ 2 ^ width * guards width n + 2 ^ (width - 1)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.two_pow_pos _)

private theorem lift_match_mask {w : ℕ} (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hfit : width * bs.length ≤ w)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width bs.length)
    let rep := word (ones width bs.length)
    let e := ((word query * rep) ^^^ word (pack width bs)) &&& word (pack width cs)
    (((e + g) - rep) ^^^ g) &&& g = word (flagWord width (matchFlags query bs cs)) := by
  have hg := guard_ones width bs.length hw
  have hrep : ones width bs.length < 2 ^ w := by
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      have ha' : a = 1 := (List.mem_replicate.mp ha).2
      rw [ha']
      exact Nat.one_lt_two_pow (by omega)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep
      (hg.trans (Nat.le_add_left _ _))]
  exact congrArg (BitVec.ofNat w) (match_mask_flags width query bs cs hw hl hq hb hc)

private theorem lift_rank_mask {w : ℕ} (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hfit : width * xs.length ≤ w) (hq : query < 2 ^ (width - 1))
    (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width xs.length)
    let rep := word (ones width xs.length)
    ((((g + word (pack width xs)) - word query * rep) ^^^ g) &&& g) =
      word (flagWord width (rankFlags query xs)) := by
  let H := 2 ^ (width - 1)
  have hrep : query * ones width xs.length < 2 ^ w := by
    rw [← pack_replicate]
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      rw [(List.mem_replicate.mp ha).2]
      exact hq.trans (highBit_lt width hw)
  have hg : query * ones width xs.length ≤ guards width xs.length + pack width xs := by
    have he : guards width xs.length = H * ones width xs.length := pack_replicate _ _ _
    rw [he]
    exact (Nat.mul_le_mul_right _ hq.le).trans (Nat.le_add_right _ _)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep hg]
  exact congrArg (BitVec.ofNat w) (rank_mask_flags width query xs hw hq hx)

private theorem filter_prefix_length {α : Type*} (p : α → Bool) (xs : List α) (k : ℕ)
    (hk : k ≤ xs.length)
    (h : ∀ i (hi : i < xs.length), p xs[i] = true ↔ i < k) :
    (xs.filter p).length = k := by
  induction xs generalizing k with
  | nil => exact (Nat.eq_zero_of_le_zero (by simpa using hk)).symm
  | cons x xs ih =>
    have hhead : p x = true ↔ 0 < k := h 0 (by simp)
    have htail (i : ℕ) (hi : i < xs.length) : p xs[i] = true ↔ i < k - 1 := by
      have hh := h (i + 1) (by simpa using hi)
      refine hh.trans ?_
      omega
    cases k with
    | zero =>
      have hf : p x = false := Bool.eq_false_iff.mpr (fun ht => by have := hhead.mp ht; omega)
      simp [hf, ih 0 (Nat.zero_le _) htail]
    | succ k =>
      have ht : p x = true := hhead.mpr (Nat.zero_lt_succ _)
      have hlen : k ≤ xs.length := by simpa using hk
      simp [ht, ih k hlen (by simpa using htail)]

private theorem selectedRank_correct (width query : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hs : xs.Pairwise (· ≤ ·)) :
    selectedRow width (flagWord width (rankFlags query xs)) =
      (xs.filter fun x => decide (x < query)).length := by
  let flags := rankFlags query xs
  let k := selectedRow width (flagWord width flags)
  have hlen : flags.length = xs.length := by simp [flags, rankFlags]
  obtain ⟨hle, hpref, hlast⟩ := selectedRow_correct width hw flags
  change k ≤ flags.length at hle
  change ∀ i, flags[i]? = some true → i < k at hpref
  change 0 < k → flags[k - 1]? = some true at hlast
  have hkl : k ≤ xs.length := hlen ▸ hle
  have hiff (i : ℕ) (hi : i < xs.length) : flags[i]? = some true ↔ xs[i] < query := by
    simp [flags, rankFlags, List.getElem?_map, List.getElem?_eq_getElem hi]
  symm
  apply filter_prefix_length _ _ _ hkl
  intro i hi
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => hpref i ((hiff i hi).mpr h)
  · intro hki
    have hkpos : 0 < k := by omega
    have hlastValid : k - 1 < xs.length := by omega
    have hlastKey := (hiff (k - 1) hlastValid).mp (hlast hkpos)
    by_cases hil : i = k - 1
    · subst i
      exact hlastKey
    · have hi' : i < k - 1 := by omega
      have hordered := (List.pairwise_iff_getElem.mp hs) i (k - 1) hi hlastValid hi'
      exact hordered.trans_lt hlastKey

set_option maxHeartbeats 1000000 in
/-- The actual instruction trace computes the strict rank in a sorted
packed array, including empty arrays and repeated field values. -/
theorem rankRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (xs : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * xs.length ≤ w)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1))
    (hs : xs.Pairwise (· ≤ ·)) :
    let start := ((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width xs)))).setReg 2
      (.word (BitVec.ofNat w (ones width xs.length)))).setReg 3
      (.word (BitVec.ofNat w (guards width xs.length)))).setReg 4
      (.word (BitVec.ofNat w width))
    let f := run junk rankRows ω ⟨0, start, .running⟩ 13
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (xs.filter fun key =>
      decide (key < query)).length) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width xs.length)
  let rep := word (ones width xs.length)
  let xpack := word (pack width xs)
  let mask := flagWord width (rankFlags query xs)
  let prefixResult := (start.setReg 6 (.word (word query * rep))).setReg 7 (.word (g + xpack))
  let ready := prefixResult.setReg 6 (.word (word mask))
  have hconv : ((((g + xpack) - word query * rep) ^^^ g) &&& g) = word mask :=
    lift_rank_mask width query xs hw hfit hq hx
  have hbefore : run junk rankRows ω ⟨0, start, .running⟩ 5 = ⟨5, ready, .running⟩ := by
    dsimp only [word, g, rep, xpack] at hconv
    simp [run, Function.iterate_succ_apply', step, rankRows, rankRowsBody, ready, prefixResult, start, word, g, rep, xpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hmask : mask < 2 ^ w := by
    have hb := flagWord_bound width hw (rankFlags query xs)
    simp only [rankFlags, List.length_map] at hb
    exact hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 4 = .word (word width) := by
    simp [ready, prefixResult, start, word, g, rep, xpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, prefixResult, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω rankRowsBody ready 4 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  have hs' : selectedRow width mask = (xs.filter fun key => decide (key < query)).length :=
    selectedRank_correct width query hw xs hs
  have hf : f = run junk (rankRowsBody ++ finishRows rankRowsBody.length 4 6) ω
      ⟨rankRowsBody.length, ready, .running⟩ 8 := by
    change run junk rankRows ω ⟨0, start, .running⟩ 13 = _
    rw [show 13 = 5 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  exact ⟨hfinish.1, hfinish.2.1.trans (congrArg (fun x => Val.word (word x)) hs'),
    hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2⟩

private theorem matchFlag_iff (query : ℕ) (bs cs : List ℕ) (i : ℕ) :
    (matchFlags query bs cs)[i]? = some true ↔ rowMatchesAt query bs cs i := by
  unfold matchFlags rowMatchesAt
  rw [List.getElem?_zipWith_eq_some]
  constructor
  · rintro ⟨b, c, hb, hc, he⟩
    exact ⟨b, c, hb, hc, of_decide_eq_true he⟩
  · rintro ⟨b, c, hb, hc, h⟩
    exact ⟨b, c, hb, hc, decide_eq_true h⟩

set_option maxHeartbeats 1100000 in
/-- Match all stored rows in one word. If the row masks encode the
paths of a compressed binary trie, this supplies its matching query.
The program also handles tables with zero or several matching rows. -/
theorem matchRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (branches cares : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * branches.length ≤ w)
    (hl : branches.length = cares.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ branches, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cares, c < 2 ^ (width - 1)) :
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width branches)))).setReg 2
      (.word (BitVec.ofNat w (pack width cares)))).setReg 3
      (.word (BitVec.ofNat w (ones width branches.length)))).setReg 4
      (.word (BitVec.ofNat w (guards width branches.length)))).setReg 5
      (.word (BitVec.ofNat w width))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ branches.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt query branches cares i → i < k) ∧
        (0 < k → rowMatchesAt query branches cares (k - 1)) := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width branches.length)
  let rep := word (ones width branches.length)
  let bpack := word (pack width branches)
  let cpack := word (pack width cares)
  let flags := matchFlags query branches cares
  let mask := flagWord width flags
  let ready := start.setReg 6 (.word (word mask))
  have hconv : (((((word query * rep ^^^ bpack) &&& cpack) + g) - rep) ^^^ g) &&& g = word mask :=
    lift_match_mask width query branches cares hw hfit hl hq hb hc
  have hbefore : run junk matchRows ω ⟨0, start, .running⟩ 7 = ⟨7, ready, .running⟩ := by
    dsimp only [word, g, rep, bpack, cpack] at hconv
    simp [run, Function.iterate_succ_apply', step, matchRows, matchRowsBody, ready, start, word, g, rep, bpack, cpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hflen : flags.length = branches.length := by simp [flags, matchFlags, hl]
  have hmask : mask < 2 ^ w := by
    have hm := flagWord_bound width hw flags
    rw [hflen] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 5 = .word (word width) := by
    simp [ready, start, word, g, rep, bpack, cpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω matchRowsBody ready 5 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  obtain ⟨hsize, hmax, hchosen⟩ := selectedRow_correct width hw flags
  have hf : f = run junk (matchRowsBody ++ finishRows matchRowsBody.length 5 6) ω
      ⟨matchRowsBody.length, ready, .running⟩ 8 := by
    change run junk matchRows ω ⟨0, start, .running⟩ 15 = _
    rw [show 15 = 7 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  refine ⟨hfinish.1, hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2,
    selectedRow width mask, hflen ▸ hsize, hfinish.2.1, ?_, ?_⟩
  · intro i h
    exact hmax i ((matchFlag_iff query branches cares i).mpr h)
  · intro h
    exact (matchFlag_iff query branches cares (selectedRow width mask - 1)).mp (hchosen h)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_append (r : ℕ) (a b : List ℕ) :
    pack r (a ++ b) = 2 ^ (r * a.length) * pack r b + pack r a := by
  induction a with
  | nil => simp [pack]
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.mul_succ, pow_add]
    ring

theorem pack_split (r : ℕ) (a b : List ℕ) (ha : ∀ x ∈ a, x < 2 ^ r) :
    (pack r (a ++ b) &&& (2 ^ (r * a.length) - 1)) = pack r a ∧
    pack r (a ++ b) >>> (r * a.length) = pack r b := by
  have hsmall := pack_bound r a ha
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, pack_append, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hsmall]
  · rw [Nat.shiftRight_eq_div_pow, pack_append, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hsmall, Nat.add_zero]

/-- Insert one digit at a known position, shifting the fields above it up. -/
theorem pack_insert (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ b)
    ((((word >>> p) <<< r) + x) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ x :: b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a b ha
  dsimp only
  rw [hlo, hhi, pack_append, pack]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Erase one digit by rejoining the same lower fields with the shifted suffix. -/
theorem pack_erase (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ x :: b)
    ((word >>> (p + r)) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a (x :: b) ha
  have hh : pack r (x :: b) >>> r = pack r b := by
    rw [pack, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hx, Nat.add_zero]
  dsimp only
  rw [hlo, Nat.shiftRight_add, hhi, hh, pack_append]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Skip one field at the split and rejoin the suffix with the prefix.
Input registers hold the packed word, split bit, and width. -/
def erasePackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

theorem word_shl (w x k : ℕ) (hk : k < 2 ^ w) :
    BitVec.ofNat w x <<< (BitVec.ofNat w k).toNat = BitVec.ofNat w (x <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem word_shr (w x k : ℕ) (hx : x < 2 ^ w) (hk : k < 2 ^ w) :
    BitVec.ofNat w x >>> (BitVec.ofNat w k).toNat = BitVec.ofNat w (x >>> k) := by
  have hshr : x >>> k < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hshr]

theorem word_mask (w p : ℕ) (hw : 0 < w) (hp : p < 2 ^ w) :
    (BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat) - BitVec.ofNat w 1 =
      BitVec.ofNat w (2 ^ p - 1) := by
  rw [word_shl w 1 p hp, Nat.shiftLeft_eq, Nat.one_mul,
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.two_pow_pos p)]

set_option maxHeartbeats 850000 in
theorem insertPackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W (pack r (a ++ b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W x))
    let f := run junk insertPackedRow ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ x :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  rw [hd] at hfit
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hrw : r < 2 ^ w := (show r ≤ w by omega).trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ b)
  have hmem : ∀ y ∈ a ++ b, y < 2 ^ r := by
    intro y hy
    exact (List.mem_append.mp hy).elim (ha y) (hb y)
  have hsize : r * (a ++ b).length ≤ w := by
    simp only [List.length_append, Nat.mul_add]
    change p + r * b.length ≤ w
    omega
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hsize)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> p)
  let moved := W ((orig >>> p) <<< r)
  let filled := W (((orig >>> p) <<< r) + x)
  let placed := W ((((orig >>> p) <<< r) + x) <<< p)
  have hresult : placed + lo = W (pack r (a ++ x :: b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_insert r a b x ha)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsuffix : W orig >>> (W p).toNat = suffix := word_shr w orig p horig hp
  have hmoved : suffix <<< (W r).toNat = moved := word_shl w (orig >>> p) r hrw
  have hfilled : moved + W x = filled := (BitVec.ofNat_add _ _).symm
  have hplaced : filled <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsuffix hmoved hfilled hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', insertPackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, -BitVec.shiftLeft_add_distrib, hmask, hlow,
    hsuffix, hmoved, hfilled, hplaced, hresult]

set_option maxHeartbeats 850000 in
theorem erasePackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := ((m.setReg 0 (.word (W (pack r (a ++ x :: b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))
    let f := run junk erasePackedRow ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hsize : p + r ≤ w := by omega
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hpr : p + r < 2 ^ w := hsize.trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ x :: b)
  have hmem : ∀ y ∈ a ++ x :: b, y < 2 ^ r := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hb y hy
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hfit)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> (p + r))
  let placed := W ((orig >>> (p + r)) <<< p)
  have hresult : placed + lo = W (pack r (a ++ b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_erase r a b x ha hx)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsum : W p + W r = W (p + r) := (BitVec.ofNat_add _ _).symm
  have hsuffix : W orig >>> (W (p + r)).toNat = suffix := word_shr w orig (p + r) horig hpr
  have hplaced : suffix <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsum hsuffix hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', erasePackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, hmask, hlow, hsum, hsuffix, hplaced, hresult]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem pack_range (r n : ℕ) (f : ℕ → ℕ) :
    pack r ((List.range n).map f) = ∑ i ∈ Finset.range n, 2 ^ (r * i) * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.range_succ, List.map_append, pack_append, Finset.sum_range_succ, ih]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, pack,
      Nat.mul_zero, Nat.zero_add]
    exact Nat.add_comm _ _

/-- The coefficient on the diagonal indexed by t in the product of two
radix expansions. -/
def blockCoeff (a b : ℕ) (f g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ ij ∈ (Finset.range a ×ˢ Finset.range b).filter (fun ij => ij.1 + ij.2 = t),
    f ij.1 * g ij.2

/-- Equal-parity blocks are spaced by two blocks, so long products can
be grouped according to their convolution diagonals. -/
theorem pack_block_product (r a b : ℕ) (f g : ℕ → ℕ) :
    pack r ((List.range a).map f) * pack r ((List.range b).map g) =
      pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
  let s := Finset.range a ×ˢ Finset.range b
  have hmaps : ∀ ij ∈ s, ij.1 + ij.2 ∈ Finset.range (a + b) := by
    intro ij hij
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hij
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  let terms := fun ij : ℕ × ℕ => 2 ^ (r * (ij.1 + ij.2)) * (f ij.1 * g ij.2)
  calc
    pack r ((List.range a).map f) * pack r ((List.range b).map g) = ∑ ij ∈ s, terms ij := by
      rw [pack_range, pack_range]
      dsimp only [s]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [terms]
      rw [Nat.mul_add, pow_add]
      ring
    _ = ∑ t ∈ Finset.range (a + b), ∑ ij ∈ s with ij.1 + ij.2 = t, terms ij :=
      (Finset.sum_fiberwise_of_maps_to hmaps terms).symm
    _ = pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
      rw [pack_range]
      apply Finset.sum_congr rfl
      intro t ht
      unfold blockCoeff
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      have hd := (Finset.mem_filter.mp hij).2
      simp only [terms, hd]

/-- A diagonal contains at most a terms, because the first input field
uniquely determines its partner on that diagonal. -/
theorem blockCoeff_bound (a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G) :
    blockCoeff a b f g t ≤ a * (F * G) := by
  let s := (Finset.range a ×ˢ Finset.range b).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 = t)
  have hs (ij : ℕ × ℕ) (hi : ij ∈ s) : ij.1 < a ∧ ij.2 < b := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  have hcard : s.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun ij h => Finset.mem_range.mpr (hs ij h).1
    · intro p hp q hq hfirst
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hsnd : p.2 = q.2 := by omega
      exact Prod.ext hfirst hsnd
  calc
    blockCoeff a b f g t = ∑ ij ∈ s, f ij.1 * g ij.2 := rfl
    _ ≤ ∑ _ij ∈ s, F * G := Finset.sum_le_sum fun ij hi =>
      Nat.mul_le_mul (hf _ (hs ij hi).1) (hg _ (hs ij hi).2)
    _ = s.card * (F * G) := by simp
    _ ≤ a * (F * G) := Nat.mul_le_mul_right _ hcard

/-- Read field t when all fields fit within the radix. -/
theorem pack_range_field (r n : ℕ) (f : ℕ → ℕ) (t : ℕ)
    (ht : t < n) (hf : ∀ i < n, f i < 2 ^ r) :
    (pack r ((List.range n).map f) >>> (r * t)) &&& (2 ^ r - 1) = f t := by
  let cs := (List.range n).map f
  have hcs : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hf i (List.mem_range.mp hi)
  change (pack r cs >>> (r * t)) &&& (2 ^ r - 1) = f t
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < r
  · rw [show decide (i < r) = true from decide_eq_true hi, Bool.and_true,
      pack_testBit r cs hcs t i hi]
    have hh : t < (List.range n).length := List.length_range.symm ▸ ht
    simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hh, List.getElem_range,
      Option.map_some, Option.getD_some]
  · have hb := hf _ ht
    have hzero : (f t).testBit i = false := by
      by_contra h
      have hp : 2 ^ i ≤ f t :=
        Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (Bool.eq_true_of_not_eq_false h))
      have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      exact (Nat.not_lt_of_ge (hle.trans hp)) hb
    simp [hi, hzero]

/-- Read a desired diagonal out of the product when the bound on each
diagonal prevents carries into its neighbors. -/
theorem block_product_field (r a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (ht : t < a + b) (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G)
    (hfit : a * (F * G) < 2 ^ r) :
    ((pack r ((List.range a).map f) * pack r ((List.range b).map g)) >>> (r * t))
      &&& (2 ^ r - 1) = blockCoeff a b f g t := by
  rw [pack_block_product]
  exact pack_range_field r (a + b) _ t ht (fun i _ =>
    (blockCoeff_bound a b f g i F G hf hg).trans_lt hfit)

/-- Reversing the second sequence gathers the pairwise products into
the central field. -/
theorem central_block_coeff (n : ℕ) (f g : ℕ → ℕ) :
    blockCoeff n n f (fun i => g (n - 1 - i)) (n - 1) = ∑ i ∈ Finset.range n, f i * g i := by
  rw [blockCoeff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  have hj : n - 1 - i < n := by omega
  rw [Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr hj)]
  · have hs : i + (n - 1 - i) = n - 1 := Nat.add_sub_cancel' (by omega)
    have hback : n - 1 - (n - 1 - i) = i := by omega
    simp [hs, hback]
  · intro j hj' hne
    exact if_neg (fun he => hne (by omega))

private theorem zip_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).zipWith (· + ·) (xs.map g) = xs.map (fun i => f i + g i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg ((f i + g i) :: ·) ih

/-- The two parity products can be added before extracting the central
field when the combined coefficient bound prevents any carry. -/
theorem combined_central_field (r n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ)
    (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hfit : n * (F * G + P * Q) < 2 ^ r) :
    let first := pack r ((List.range n).map f) *
      pack r ((List.range n).map (fun j => g (n - 1 - j)))
    let second := pack r ((List.range n).map p) *
      pack r ((List.range n).map (fun j => q (n - 1 - j)))
    (((first + second) >>> (r * (n - 1))) &&& (2 ^ r - 1)) =
      (∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i := by
  intro first second
  dsimp only [first, second]
  rw [pack_block_product, pack_block_product, pack_add _ _ _ (by simp), zip_map_add]
  rw [pack_range_field r (n + n) _ (n - 1) (by omega)]
  · rw [central_block_coeff, central_block_coeff]
  · intro i hi
    have hfg := blockCoeff_bound n n f (fun j => g (n - 1 - j)) i F G hf
      (fun j hj => hg _ (by omega))
    have hpq := blockCoeff_bound n n p (fun j => q (n - 1 - j)) i P Q hp
      (fun j hj => hq _ (by omega))
    exact (Nat.add_le_add hfg hpq).trans_lt (by simpa only [Nat.mul_add] using hfit)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Read the same subfield of every packed field with one shift and a
repeated mask. The mask rejects all positions where a shift could move
a bit across a field boundary. -/
theorem extract_field_band (r offset band : ℕ) (xs : List ℕ)
    (hr : 0 < r) (hfit : offset + band ≤ r) (hxs : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> offset) &&& pack r (List.replicate xs.length (2 ^ band - 1)) =
      pack r (xs.map fun x => (x >>> offset) &&& (2 ^ band - 1)) := by
  have hlimit : 2 ^ band ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left ..) hfit)
  have hsmall : 2 ^ band - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le hlimit
  have hm : ∀ x ∈ List.replicate xs.length (2 ^ band - 1), x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hsmall
  have hb : ∀ x ∈ xs.map (fun x => (x >>> offset) &&& (2 ^ band - 1)), x < 2 ^ r := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact Nat.and_lt_two_pow _ hsmall
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / r
  let t := i % r
  have ht : t < r := Nat.mod_lt _ hr
  have hi : i = r * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hi, Nat.testBit_and, pack_testBit _ _ hm j t ht, pack_testBit _ _ hb j t ht,
    List.getElem?_replicate, List.getElem?_map]
  by_cases hj : j < xs.length
  · simp only [if_pos hj, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Nat.testBit_two_pow_sub_one, Nat.testBit_and]
    by_cases ht' : t < band
    · have ht0 : offset + t < r := by omega
      have hindex : offset + (r * j + t) = r * j + (offset + t) := by omega
      rw [show decide (t < band) = true from decide_eq_true ht', Bool.and_true, Bool.and_true,
        Nat.testBit_shiftRight, hindex, pack_testBit _ _ hxs j _ ht0,
        List.getElem?_eq_getElem hj, Option.getD_some, Nat.testBit_shiftRight]
    · simp [ht']
  · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]

private theorem pairedBlocks_bounds {b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b) :
    ∀ x ∈ (List.range count).map (fun i => 2 ^ b * odd i + even i), x < 2 ^ (2 * b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have he := heven i (List.mem_range.mp hi)
  have ho := hodd i (List.mem_range.mp hi)
  have hp : 2 ^ b * (odd i + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ho
  rw [Nat.mul_add, mul_one] at hp
  rw [two_mul, pow_add]
  omega

theorem pairedBlocks_fit {w b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b)
    (hfit : 2 * b * count ≤ w) : pairedBlocks b count even odd < 2 ^ w := by
  apply (pack_bound _ _ (pairedBlocks_bounds heven hodd)).trans_le
  exact Nat.pow_le_pow_right (by decide) (by simpa only [List.length_map, List.length_range] using hfit)

/-- Take either parity of a word using the same repeated block mask. -/
theorem pairedBlocks_extract (b count : ℕ) (even odd : ℕ → ℕ)
    (hb : 0 < b) (heven : ∀ i < count, even i < 2 ^ b)
    (hodd : ∀ i < count, odd i < 2 ^ b) :
    pairedBlocks b count even odd &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map even) ∧
    (pairedBlocks b count even odd >>> b) &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map odd) := by
  let xs := (List.range count).map (fun i => 2 ^ b * odd i + even i)
  have hxs : ∀ x ∈ xs, x < 2 ^ (2 * b) := pairedBlocks_bounds heven hodd
  constructor
  · have h := extract_field_band (2 * b) 0 b xs (by omega) (by omega) hxs
    simp only [Nat.shiftRight_zero, xs, List.length_map, List.length_range,
      List.map_map, Function.comp_def] at h
    change (pack (2 * b) xs &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (heven _ (List.mem_range.mp hi))]
  · have h := extract_field_band (2 * b) b b xs (by omega) (by omega) hxs
    simp only [xs, List.length_map, List.length_range, List.map_map, Function.comp_def] at h
    change ((pack (2 * b) xs >>> b) &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (heven _ (List.mem_range.mp hi)), Nat.add_zero,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hodd _ (List.mem_range.mp hi))]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

private theorem sum_pow_bit (s : Finset ℕ) (i : ℕ) :
    (∑ p ∈ s, 2 ^ p).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

/-- A set bit is represented by a one at the corresponding field's
least significant position. -/
def spreadBits (width : ℕ) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, 2 ^ (width * i)

/-- Collect the bits after scattering them into separately spaced fields. -/
def collectBits (width count x : ℕ) : ℕ :=
  ((x * collector width count) >>> (width * (count - 1))) &&& (2 ^ count - 1)

private theorem mixed_digit_eq {r a b i j : ℕ} (hr : 0 < r) (hi : i < r) (hj : j < r)
    (he : r * a + i = r * b + j) : a = b ∧ i = j := by
  have hd : i = j := by
    have hm := congrArg (· % r) he
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel he), rfl⟩

/-- The product has no carries. A term from input field i and multiplier
field j has remainder j modulo the field width. Its quotient equals
count - 1 exactly when i = j. -/
theorem collectBits_correct (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) :
    collectBits width count (spreadBits width indices) = ∑ i ∈ indices, 2 ^ i := by
  let pairs := indices ×ˢ Finset.range count
  let exp : ℕ × ℕ → ℕ := fun p => width * (p.1 + (count - 1 - p.2)) + p.2
  have hinj : Set.InjOn exp ↑pairs := by
    intro a ha b hb he
    have hau := (Finset.mem_product.mp ha).2
    have hbu := (Finset.mem_product.mp hb).2
    have ha' := (Finset.mem_range.mp hau).trans_le hc
    have hb' := (Finset.mem_range.mp hbu).trans_le hc
    obtain ⟨hl, hr⟩ := mixed_digit_eq hw ha' hb' he
    have hf : a.1 = b.1 := by omega
    exact Prod.ext hf hr
  have hmul : spreadBits width indices * collector width count = ∑ p ∈ pairs.image exp, 2 ^ p := by
    rw [Finset.sum_image hinj]
    dsimp only [pairs]
    rw [Finset.sum_product]
    unfold spreadBits collector
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i him
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjm
    dsimp only [exp]
    rw [← pow_add, Nat.mul_add, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [collectBits, hmul, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, sum_pow_bit, sum_pow_bit]
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨⟨i, p⟩, hp, hp'⟩ := Finset.mem_image.mp he
    obtain ⟨him, hpm⟩ := Finset.mem_product.mp hp
    have hpl := Finset.mem_range.mp hpm
    obtain ⟨hpair, hpos⟩ := mixed_digit_eq hw (hpl.trans_le hc) (hj.trans_le hc) hp'
    have hij : i = j := by omega
    exact hij ▸ him
  · intro hj
    have hjlt := hi j hj
    refine ⟨Finset.mem_image.mpr ⟨(j, j), Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr hjlt⟩, ?_⟩, hjlt⟩
    change width * (j + (count - 1 - j)) + j = width * (count - 1) + j
    rw [Nat.add_sub_cancel' (by omega : j ≤ count - 1)]

theorem word_low_after_shift (w x offset count : ℕ) (hfit : offset + count ≤ w) :
    (BitVec.ofNat w x >>> (BitVec.ofNat w offset).toNat) &&& BitVec.ofNat w (2 ^ count - 1) =
      BitVec.ofNat w ((x >>> offset) &&& (2 ^ count - 1)) := by
  have hoff : offset < 2 ^ w := (show offset ≤ w by omega).trans_lt Nat.lt_two_pow_self
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h : i < count
  · have he : offset + i < w := by omega
    simp [h, he]
  · simp [h]

/-- Collect the spaced bits using registers for the input, multiplier,
target field offset, and the final low-bit mask. -/
def collectPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem collectPackedBits_eval (w width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    ((W (spreadBits width indices) * W (collector width count)) >>>
      (W (width * (count - 1))).toNat) &&& W (2 ^ count - 1) =
      W (∑ i ∈ indices, 2 ^ i) := by
  intro W
  dsimp only [W]
  rw [BitVec.ofNat_mul_ofNat, word_low_after_shift _ _ _ _ hfit]
  exact congrArg (BitVec.ofNat w) (collectBits_correct width count indices hw hc hi)

set_option maxHeartbeats 500000 in
theorem collectPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W (spreadBits width indices)))).setReg 1
      (.word (W (collector width count)))).setReg 2 (.word (W (width * (count - 1))))).setReg 3
      (.word (W (2 ^ count - 1)))
    let f := run junk collectPackedBits ω ⟨0, start, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (W (∑ i ∈ indices, 2 ^ i)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  have hconv := collectPackedBits_eval w width count indices hw hc hi hfit
  simp [f, start, W, run, Function.iterate_succ_apply', step, collectPackedBits,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, hconv]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

@[simp] theorem Mem.putWords_heap {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).heap = m.heap := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_next {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).next = m.next := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_coin {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).coin = m.coin := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.setReg_self_value {w : ℕ} (m : Mem w) (r : ℕ) :
    m.setReg r (m.regs r) = m := by
  cases m
  simp [Mem.setReg, Function.update_eq_self]

theorem Mem.putWords_outside {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) (i : ℕ)
    (hi : i < start ∨ start + xs.length ≤ i) : (m.putWords start xs).regs i = m.regs i := by
  induction xs generalizing m start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    have he : i ≠ start := by omega
    have ht : i < start + 1 ∨ start + 1 + xs.length ≤ i := by omega
    rw [Mem.putWords, ih _ _ ht]
    simp [Mem.setReg, Function.update_of_ne he]

theorem Mem.putWords_at {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (i : ℕ) (hi : i < xs.length) : (m.putWords start xs).regs (start + i) =
      .word (BitVec.ofNat w xs[i]) := by
  induction xs generalizing m start i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero, Mem.putWords, Mem.putWords_outside _ _ _ _ (Or.inl (by omega))]
      simp [Mem.setReg]
    | succ i =>
      rw [Mem.putWords, show start + i.succ = (start + 1) + i by omega]
      exact ih _ _ i (by simpa using hi)

theorem Mem.putWords_existing {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (h : ∀ i (hi : i < xs.length), m.regs (start + i) = .word (BitVec.ofNat w xs[i])) :
    m.putWords start xs = m := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have hx := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hx
    have hstart : m.setReg start (.word (BitVec.ofNat w x)) = m := by
      rw [← hx, Mem.setReg_self_value]
    rw [Mem.putWords, hstart]
    apply ih
    intro i hi
    rw [show start + 1 + i = start + (i + 1) by omega]
    exact h (i + 1) (by simpa using hi)

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

set_option maxHeartbeats 850000 in
theorem packMaskedBlocks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (b n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hF : F < 2 ^ b) (hG : G < 2 ^ b) (hP : P < 2 ^ b) (hQ : Q < 2 ^ b)
    (hcarry : n * (F * G + P * Q) < 2 ^ (2 * b))
    (hwidth : 2 * b * n ≤ w) :
    let W := BitVec.ofNat w
    let input := pairedBlocks b n f p
    let multipliers := pairedBlocks b n (fun i => g (n - 1 - i)) (fun i => q (n - 1 - i))
    let start := m.putWords 0 [input, multipliers, evenBlockMask b n, b,
      2 * b * (n - 1), 2 ^ (2 * b) - 1]
    let out := run junk packMaskedBlocks ω ⟨0, start, .running⟩ 12
    out.status = .halted ∧ out.mem.regs 0 =
      .word (W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W input multipliers start out
  let grev := fun i => g (n - 1 - i)
  let qrev := fun i => q (n - 1 - i)
  let mask := evenBlockMask b n
  let radix := 2 * b
  let off := radix * (n - 1)
  have hsmallF : ∀ i < n, f i < 2 ^ b := fun i h => (hf i h).trans_lt hF
  have hsmallP : ∀ i < n, p i < 2 ^ b := fun i h => (hp i h).trans_lt hP
  have hsmallG : ∀ i < n, grev i < 2 ^ b := fun i h => (hg _ (by omega)).trans_lt hG
  have hsmallQ : ∀ i < n, qrev i < 2 ^ b := fun i h => (hq _ (by omega)).trans_lt hQ
  have hinput : input < 2 ^ w := pairedBlocks_fit hsmallF hsmallP hwidth
  have hmult : multipliers < 2 ^ w := pairedBlocks_fit hsmallG hsmallQ hwidth
  have hsum : off + radix ≤ w := by
    change 2 * b * (n - 1) + 2 * b ≤ w
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hwidth
  have hbb : b < 2 ^ w := (show b ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hshift (x : ℕ) (hx : x < 2 ^ w) : W x >>> (W b).toNat = W (x >>> b) := by
    apply BitVec.eq_of_toNat_eq
    have hx' : x >>> b < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
    simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hbb, Nat.mod_eq_of_lt hx']
  obtain ⟨hinEven, hinOdd⟩ := pairedBlocks_extract b n f p hb hsmallF hsmallP
  obtain ⟨hmulEven, hmulOdd⟩ := pairedBlocks_extract b n grev qrev hb hsmallG hsmallQ
  have hiEven : W input &&& W mask = W (pack radix ((List.range n).map f)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hinEven
  have hiOdd : (W input >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map p)) := by
    rw [hshift _ hinput, ← BitVec.ofNat_and]
    exact congrArg W hinOdd
  have hsEven : W multipliers &&& W mask = W (pack radix ((List.range n).map grev)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hmulEven
  have hsOdd : (W multipliers >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map qrev)) := by
    rw [hshift _ hmult, ← BitVec.ofNat_and]
    exact congrArg W hmulOdd
  have hend :
      ((W (pack radix ((List.range n).map f)) * W (pack radix ((List.range n).map grev)) +
        W (pack radix ((List.range n).map p)) * W (pack radix ((List.range n).map qrev))) >>>
          (W off).toNat) &&& W (2 ^ radix - 1) =
        W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i) := by
    simp only [W, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, word_low_after_shift _ _ _ _ hsum]
    exact congrArg W (combined_central_field radix n f g p q F G P Q hn hf hg hp hq hcarry)
  dsimp only [W, input, multipliers, radix, off, mask, grev, qrev] at hiEven hiOdd hsEven hsOdd hend
  simp [out, start, W, input, multipliers, run, Function.iterate_succ_apply', step,
    packMaskedBlocks, Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
    hiEven, hiOdd, hsEven, hsOdd, hend]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

@[simp] theorem mem_bitSupport {x i : ℕ} : i ∈ bitSupport x ↔ x.testBit i = true := by
  simp [bitSupport]

theorem bitSupport_shiftLeft (x s : ℕ) :
    bitSupport (x <<< s) = (bitSupport x).image (· + s) := by
  ext i
  simp only [Finset.mem_image, mem_bitSupport, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨i - s, hm, Nat.sub_add_cancel hi⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hj⟩

theorem disjoint_bits_iff (x y : ℕ) :
    Disjoint (bitSupport x) (bitSupport y) ↔ x &&& y = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun he =>
      h (mem_bitSupport.mpr (Bool.and_eq_true_iff.mp he).1)
        (mem_bitSupport.mpr (Bool.and_eq_true_iff.mp he).2))
  · intro h i hx hy
    have he := congrArg (fun a : ℕ => a.testBit i) h
    simp [Nat.testBit_and, mem_bitSupport.mp hx, mem_bitSupport.mp hy] at he

/-- Every existing bit and every new bit together forbid at most one
translation. One more candidate than the product of the support sizes
is enough to find a disjoint translation. -/
theorem exists_disjoint_shift (x outside count : ℕ)
    (h : (bitSupport x).card * (bitSupport outside).card < count) :
    ∃ s < count, (x <<< s) &&& outside = 0 := by
  let excluded := ((bitSupport x) ×ˢ (bitSupport outside)).image (fun p => p.2 - p.1)
  have hcard : excluded.card < (Finset.range count).card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt ?_ h
    exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
  obtain ⟨s, hs, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨s, Finset.mem_range.mp hs, (disjoint_bits_iff _ _).mp ?_⟩
  rw [bitSupport_shiftLeft, Finset.disjoint_left]
  intro i hi ho
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  apply hn
  apply Finset.mem_image.mpr
  exact ⟨(j, j + s), Finset.mem_product.mpr ⟨hj, ho⟩, Nat.add_sub_cancel_left _ _⟩

theorem shift_budget_from_sparse_support (x outside k : ℕ) (hk : 2 ≤ k)
    (hbits : (bitSupport x).card + (bitSupport outside).card ≤ k) :
    (bitSupport x).card * (bitSupport outside).card < k ^ 2 / 2 := by
  let a := (bitSupport x).card
  let b := (bitSupport outside).card
  have hpos : 4 ≤ k ^ 2 := by nlinarith
  have hprod : 4 * a * b ≤ k ^ 2 := by
    have hab : a + b ≤ k := hbits
    have hle : (a + b) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hab 2
    zify at hle ⊢
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  have hmul : 4 * (a * b) ≤ k ^ 2 := by simpa only [← mul_assoc] using hprod
  change a * b < k ^ 2 / 2
  omega

/-- A block reset among a total of at most k significant bits can use
fewer than k²/2 shifts. -/
theorem exists_shift_from_sparse_support (x outside k : ℕ) (hk : 2 ≤ k)
    (hbits : (bitSupport x).card + (bitSupport outside).card ≤ k) :
    ∃ s < k ^ 2 / 2, (x <<< s) &&& outside = 0 :=
  exists_disjoint_shift x outside _ (shift_budget_from_sparse_support x outside k hk hbits)

private theorem pack_zeros (r count : ℕ) : pack r (List.replicate count 0) = 0 := by
  induction count with
  | zero => simp [pack]
  | succ n ih => simp only [List.replicate_succ, pack, ih, mul_zero, Nat.zero_add]

set_option maxHeartbeats 800000 in
/-- The mask selector treats the translated copies of the local block
as the care fields and the all-zero array as the branch fields. It
selects the largest collision-free shift in constant time. -/
theorem select_shift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x outside count : ℕ) (hr : 0 < r) (hw : r ≤ w) (hfit : r * count ≤ w)
    (ho : outside < 2 ^ (r - 1))
    (hx : ∀ s < count, x <<< s < 2 ^ (r - 1))
    (hex : (bitSupport x).card * (bitSupport outside).card < count) :
    let shifts := (List.range count).map (fun s => x <<< s)
    let W := BitVec.ofNat w
    let start := (((((m.setReg 0 (.word (W outside))).setReg 1 (.word (W 0))).setReg 2
      (.word (W (pack r shifts)))).setReg 3 (.word (W (ones r count)))).setReg 4
      (.word (W (guards r count)))).setReg 5 (.word (W r))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ s < count, f.mem.regs 0 = .word (W (s + 1)) ∧ (x <<< s) &&& outside = 0 := by
  intro shifts W start f
  let zeros := List.replicate count 0
  have hzeros : pack r zeros = 0 := pack_zeros r count
  have hb : ∀ a ∈ zeros, a < 2 ^ (r - 1) := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.two_pow_pos _
  have hc : ∀ a ∈ shifts, a < 2 ^ (r - 1) := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact hx s (List.mem_range.mp hs)
  have hrow (i : ℕ) (hi : i < count) :
      rowMatchesAt outside zeros shifts i ↔ (x <<< i) &&& outside = 0 := by
    have hz : zeros[i]? = some 0 := List.getElem?_replicate_of_lt hi
    have hs : shifts[i]? = some (x <<< i) := by
      simp [shifts, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi : i < (List.range count).length)]
    rw [rowMatchesAt, hz, hs]
    constructor
    · rintro ⟨b, c, eb, ec, hm⟩
      have eb' := Option.some.inj eb
      have ec' := Option.some.inj ec
      subst b
      subst c
      simpa [rowMatches, Nat.and_comm] using hm
    · intro hm
      exact ⟨0, x <<< i, rfl, rfl, by simpa [rowMatches, Nat.and_comm] using hm⟩
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ count, f.mem.regs 0 = .word (W k) ∧ (∀ i, rowMatchesAt outside zeros shifts i → i < k) ∧
        (0 < k → rowMatchesAt outside zeros shifts (k - 1)) := by
    simpa only [f, start, W, hzeros, show zeros.length = count by simp [zeros]] using
      matchRows_correct junk ω m r outside zeros shifts hr hw (by simpa only [zeros, List.length_replicate] using hfit)
        (by simp [zeros, shifts]) ho hb hc
  obtain ⟨hh, hheap, hn, hcoin, k, hk, hout, hmax, hfound⟩ := hspec
  obtain ⟨j, hj, hclean⟩ := exists_disjoint_shift x outside count hex
  have hkp : 0 < k := (Nat.zero_le j).trans_lt (hmax j ((hrow j hj).mpr hclean))
  have hkpos : k - 1 < count := (Nat.sub_lt hkp Nat.one_pos).trans_le hk
  have heq : k = k - 1 + 1 := (Nat.sub_add_cancel hkp).symm
  exact ⟨hh, hheap, hn, hcoin, k - 1, hkpos, hout.trans (congrArg (fun n => Val.word (W n)) heq),
    (hrow _ hkpos).mp (hfound hkp)⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

theorem agreeAbove.symm {a b p : ℕ} (h : agreeAbove a b p) : agreeAbove b a p :=
  fun i hi => (h i hi).symm

theorem agreeAbove.trans {a b c p : ℕ} (ha : agreeAbove a b p) (hb : agreeAbove b c p) :
    agreeAbove a c p := fun i hi => (ha i hi).trans (hb i hi)

private theorem xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit := congrArg (fun v : ℕ => v.testBit i) he
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_symm (a b : ℕ) : branchBit a b = branchBit b a := by
  unfold branchBit
  rw [Nat.xor_comm]

theorem differ_at_branch {a b : ℕ} (h : a ≠ b) :
    a.testBit (branchBit a b) ≠ b.testBit (branchBit a b) := by
  have hbit := Nat.testBit_log2 (xor_ne_zero h)
  change (a ^^^ b).testBit (branchBit a b) = true at hbit
  intro he
  rw [Nat.testBit_xor, he] at hbit
  simp at hbit

theorem agree_above_branch (a b : ℕ) : agreeAbove a b (branchBit a b) := by
  intro i hi
  have hn : a ^^^ b < 2 ^ i :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hbit := Nat.testBit_lt_two_pow hn
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_eq {a b j : ℕ} (ha : agreeAbove a b j) (hd : a.testBit j ≠ b.testBit j) :
    branchBit a b = j := by
  have hne : a ≠ b := fun he => hd (he ▸ rfl)
  have hb := differ_at_branch hne
  apply le_antisymm
  · by_contra! htop
    exact hb (ha _ htop)
  · by_contra! hlow
    exact hd (agree_above_branch _ _ _ hlow)

/-- Comparison is decided by the highest differing bit. -/
theorem branch_bits_of_lt {a b : ℕ} (h : a < b) :
    a.testBit (branchBit a b) = false ∧ b.testBit (branchBit a b) = true := by
  have hd := differ_at_branch h.ne
  have ha := agree_above_branch a b
  cases ha' : a.testBit (branchBit a b) <;> cases hb' : b.testBit (branchBit a b)
  · exact False.elim (hd (ha'.trans hb'.symm))
  · exact ⟨rfl, rfl⟩
  · exact False.elim ((Nat.not_lt_of_ge h.le) (Nat.lt_of_testBit _ hb' ha' ha.symm))
  · exact False.elim (hd (ha'.trans hb'.symm))

/-- There is at most one row for a query. Two distinct keys take
opposite directions at their shared branch. -/
theorem matches_unique {keys : Finset ℕ} {query a b : ℕ}
    (ha : Matches keys query a) (hb : Matches keys query b) : a = b := by
  by_contra hn
  have h₁ := ha.2 b hb.1 (fun he => hn he.symm)
  have h₂ := hb.2 a ha.1 hn
  rw [branchBit_symm b a] at h₂
  exact differ_at_branch hn (h₁.symm.trans h₂)

/-- The key of least XOR distance from the query follows all of the
query's branches. This proves existence without any machine assumption. -/
theorem exists_match (keys : Finset ℕ) (hkeys : keys.Nonempty) (query : ℕ) :
    ∃ key, Matches keys query key := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image keys (fun key => query ^^^ key) hkeys
  refine ⟨y, hy, ?_⟩
  intro z hz hzy
  let j := branchBit y z
  have hdiff : y.testBit j ≠ z.testBit j := differ_at_branch hzy.symm
  have ha : agreeAbove y z j := agree_above_branch _ _
  by_contra hno
  change query.testBit j ≠ y.testBit j at hno
  have hqz : query.testBit j = z.testBit j := by
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> cases hz' : z.testBit j <;> simp_all
  have hsmall : (query ^^^ z).testBit j = false := by simp [Nat.testBit_xor, hqz]
  have hlarge : (query ^^^ y).testBit j = true := by
    rw [Nat.testBit_xor]
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> simp_all
  have hbetter : query ^^^ z < query ^^^ y := by
    apply Nat.lt_of_testBit j hsmall hlarge
    intro i hi
    simp only [Nat.testBit_xor, ha i hi]
  exact (Nat.not_lt_of_ge (hmin z hz)) hbetter

/-- If a nearby witness shares the query's prefix above a bit, the
matched key shares that prefix as well. -/
private theorem match_agreesAbove_witness {keys : Finset ℕ} {query key witness j : ℕ}
    (hm : Matches keys query key) (hmem : witness ∈ keys) (hnear : agreeAbove query witness j) :
    agreeAbove key witness j := by
  by_cases he : key = witness
  · subst witness
    exact fun _ _ => rfl
  · intro i hi
    by_contra hbit
    have ht : j < branchBit key witness := by
      by_contra! hle
      exact hbit (agree_above_branch _ _ i (hle.trans_lt hi))
    have hmatched := hm.2 witness hmem (fun e => he e.symm)
    exact differ_at_branch he (hmatched.symm.trans (hnear _ ht))

/-- At the first discrepancy between a query and its matched key, all
keys with the same higher prefix take the matched key's direction. -/
theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

/-- Restricting a row's branch tests to positions above the pivot
recognizes exactly the keys in the selected prefix block. -/
theorem agreesAbove_iff_cared_bits {keys : Finset ℕ} {first key pivot : ℕ}
    (hf : first ∈ keys) (hk : key ∈ keys) :
    agreeAbove first key pivot ↔
      ∀ bit, pivot < bit → Cares keys key bit → first.testBit bit = key.testBit bit := by
  constructor
  · exact fun h bit hbit _ => h bit hbit
  · intro h bit hbit
    by_cases hb : branchBit first key < bit
    · exact agree_above_branch first key bit hb
    · by_cases he : first = key
      · rw [he]
      · have hbranch : pivot < branchBit first key :=
          hbit.trans_le (Nat.le_of_not_gt hb)
        have hcare : Cares keys key (branchBit first key) :=
          ⟨first, hf, he, branchBit_symm key first⟩
        exact (differ_at_branch he (h _ hbranch hcare)).elim

/-- In the selected prefix block every old row leaves the new branching
position uncared-for. A selective care-bit insertion can therefore XOR
the bitmask without clearing an old test. -/
theorem old_block_care_clear {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hne : query ≠ first)
    (hprefix : agreeAbove first key (branchBit query first))
    (hk : key ∈ keys) : ¬ Cares keys key (branchBit query first) := by
  rintro ⟨other, ho, hne', hbranch⟩
  have hother := hprefix.trans (hbranch ▸ agree_above_branch key other)
  have hb := (block_direction hfirst hk hne hprefix).symm.trans
    (block_direction hfirst ho hne hother)
  exact differ_at_branch (Ne.symm hne') (hbranch.symm ▸ hb)

private theorem clearBelow_bits (x j i : ℕ) :
    (clearBelow x j).testBit i = if i < j then false else x.testBit i := by
  unfold clearBelow
  rw [Nat.testBit_shiftLeft]
  by_cases hi : i < j
  · simp [hi, show ¬ j ≤ i from by omega]
  · have hij : j ≤ i := by omega
    simp [hi, hij, Nat.add_sub_of_le hij]

private theorem setBelow_bits (x j i : ℕ) :
    (setBelow x j).testBit i = if i < j then true else x.testBit i := by
  by_cases hi : i < j <;> simp [setBelow, Nat.testBit_or, hi]

private theorem between_agreeAbove {a b z j : ℕ} (hab : agreeAbove a b j) (haz : a < z)
    (hzb : z < b) : agreeAbove a z j := by
  by_contra h
  have hj : j < branchBit a z := by
    by_contra! he
    exact h fun i hi => agree_above_branch a z i (he.trans_lt hi)
  obtain ⟨ha, hz⟩ := branch_bits_of_lt haz
  have hbad : b.testBit (branchBit a z) = false := (hab _ hj).symm.trans ha
  have hhigh : agreeAbove b z (branchBit a z) := by
    intro i hi
    exact (hab i (hj.trans hi)).symm.trans (agree_above_branch _ _ i hi)
  exact (Nat.not_lt_of_ge hzb.le) (Nat.lt_of_testBit _ hbad hz hhigh)

private theorem same_block_diff_lt {a b j : ℕ} (hne : a ≠ b) (hpr : agreeAbove a b j)
    (hbit : a.testBit j = b.testBit j) : branchBit a b < j := by
  by_contra! hge
  by_cases he : branchBit a b = j
  · exact differ_at_branch hne (he.symm ▸ hbit)
  · exact differ_at_branch hne (hpr _ (lt_of_le_of_ne hge (fun e => he e.symm)))

/-- Clearing the bits below the first discrepancy and matching again
returns the strict successor when the original match was larger. -/
theorem successor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    query < answer ∧ answer ∈ keys ∧ ∀ z ∈ keys, query < z → answer ≤ z := by
  let j := branchBit query first
  let q := clearBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, clearBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hxa : agreeAbove query answer j := hxf.trans haf.symm
  obtain ⟨hxb, hfb⟩ := branch_bits_of_lt hlt
  have hab : answer.testBit j = true :=
    (block_direction hfirst hanswer.1 hlt.ne haf.symm).symm.trans hfb
  have hxlt : query < answer := Nat.lt_of_testBit j hxb hab hxa
  refine ⟨hxlt, hanswer.1, ?_⟩
  intro z hz hxz
  by_contra! hza
  have hxz' := between_agreeAbove hxa hxz hza
  have hfz := hxf.symm.trans hxz'
  have hza' : agreeAbove z answer j := hfz.symm.trans haf.symm
  have hzb : z.testBit j = true := (block_direction hfirst hz hlt.ne hfz).symm.trans hfb
  have hdiff := same_block_diff_lt hza.ne hza' (hzb.trans hab.symm)
  have hb := (branch_bits_of_lt hza).2
  rw [branchBit_symm] at hb hdiff
  have hq : q.testBit (branchBit answer z) = false := by simp [q, clearBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz hza.ne
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

/-- Setting the bits below the first discrepancy and matching again
returns the strict predecessor when the original match was smaller. -/
theorem predecessor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    answer < query ∧ answer ∈ keys ∧ ∀ z ∈ keys, z < query → z ≤ answer := by
  let j := branchBit query first
  let q := setBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, setBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hax : agreeAbove answer query j := haf.trans hxf.symm
  obtain ⟨hfb, hxb⟩ := branch_bits_of_lt hlt
  rw [branchBit_symm first query] at hfb hxb
  have hab : answer.testBit j = false :=
    (block_direction hfirst hanswer.1 (fun e => hlt.ne e.symm) haf.symm).symm.trans hfb
  have halt : answer < query := Nat.lt_of_testBit j hab hxb hax
  refine ⟨halt, hanswer.1, ?_⟩
  intro z hz hzx
  by_contra! haz
  have haz' := between_agreeAbove hax haz hzx
  have hfz := haf.symm.trans haz'
  have hzb : z.testBit j = false := (block_direction hfirst hz (fun e => hlt.ne e.symm) hfz).symm.trans hfb
  have hdiff := same_block_diff_lt haz.ne haz' (hab.trans hzb.symm)
  have hb := (branch_bits_of_lt haz).1
  have hq : q.testBit (branchBit answer z) = true := by simp [q, setBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz (fun e => haz.ne e.symm)
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

open Classical in
private theorem changed_branch {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let j := branchBit query first
    if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first := by
  classical
  let j := branchBit query first
  have hqf : query ≠ first := fun e => hq (e.symm ▸ hfirst.1)
  have hqk : query ≠ key := fun e => hq (e.symm ▸ hk)
  have hPrefix : agreeAbove query first j := agree_above_branch _ _
  change (if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first)
  by_cases hsame : agreeAbove first key j
  · rw [if_pos hsame]
    have hbit := block_direction hfirst hk hqf hsame
    apply branchBit_eq (hsame.symm.trans hPrefix.symm)
    intro he
    exact differ_at_branch hqf (he.symm.trans hbit.symm)
  · rw [if_neg hsame]
    have hj : j < branchBit key first := by
      by_contra! hle
      exact hsame (fun b hb => (agree_above_branch _ _ b (hle.trans_lt hb)).symm)
    refine ⟨hj, ?_⟩
    apply branchBit_eq
    · exact fun i hi => (agree_above_branch _ _ i hi).trans (hPrefix i (hj.trans hi)).symm
    · intro he
      have hne : key ≠ first := by
        intro hkf
        exact hsame fun _ _ => by rw [hkf]
      exact differ_at_branch hne (he.trans (hPrefix _ hj))

open Classical in
/-- Inserting a fresh key changes old rows only in the discrepancy
column and only in the corresponding prefix block. -/
theorem cares_insert_existing {keys : Finset ℕ} {query first key bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)) := by
  classical
  let j := branchBit query first
  have hne : query ≠ key := fun e => hq (e.symm ▸ hk)
  constructor
  · rintro ⟨z, hz, hzk, hr⟩
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      have h := changed_branch hfirst hq hk
      by_cases habove : agreeAbove first key j
      · have he : branchBit key query = j := by simpa only [j, if_pos habove] using h
        exact Or.inr ⟨hr.symm.trans he, habove⟩
      · have he : j < branchBit key first ∧ branchBit key query = branchBit key first := by
          simpa only [j, if_neg habove] using h
        have hne' : first ≠ key := by
          intro ht
          exact habove (fun _ _ => by rw [ht])
        exact Or.inl ⟨first, hfirst.1, hne', he.2.symm.trans hr⟩
    · exact Or.inl ⟨z, hz, hzk, hr⟩
  · rintro (⟨z, hz, hzk, hr⟩ | ⟨rfl, ha⟩)
    · exact ⟨z, Finset.mem_insert_of_mem hz, hzk, hr⟩
    · have he : branchBit key query = j := by
        simpa only [j, if_pos ha] using changed_branch hfirst hq hk
      exact ⟨query, Finset.mem_insert_self _ _, hne, he⟩

open Classical in
/-- The new row takes the new branch, inherits the old match's tested
positions above it, and has no tests below it. -/
theorem cares_insert_new {keys : Finset ℕ} {query first bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit) := by
  classical
  let j := branchBit query first
  have hne : first ≠ query := fun e => hq (e ▸ hfirst.1)
  constructor
  · rintro ⟨z, hz, hzq, hr⟩
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzq
    have h := changed_branch hfirst hq hz'
    rw [branchBit_symm query z] at hr
    by_cases habove : agreeAbove first z j
    · have he : branchBit z query = j := by simpa only [j, if_pos habove] using h
      exact Or.inl (hr.symm.trans he)
    · have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg habove] using h
      have hzfirst : z ≠ first := by
        intro ht
        exact habove (fun _ _ => by rw [ht])
      have hzbit : branchBit first z = bit :=
        (branchBit_symm first z).trans (he.2.symm.trans hr)
      exact Or.inr ⟨he.1.trans_eq ((branchBit_symm z first).trans hzbit), z, hz', hzfirst, hzbit⟩
  · rintro (rfl | ⟨hj, z, hz, hzf, hzbit⟩)
    · exact ⟨first, Finset.mem_insert_of_mem hfirst.1, hne, rfl⟩
    · have hd : ¬ agreeAbove first z j := by
        intro ha
        exact differ_at_branch (fun e => hzf e.symm) (ha _ (hzbit.symm ▸ hj))
      have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg hd] using changed_branch hfirst hq hz
      exact ⟨z, Finset.mem_insert_of_mem hz, fun e => hq (e ▸ hz),
        (branchBit_symm query z).trans (he.2.trans ((branchBit_symm z first).trans hzbit))⟩

theorem rank_from_successor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer := by
  obtain ⟨hqa, ham, hleast⟩ := successor_from_matching hfirst hlt hanswer
  have hnot : query ∉ keys := by
    intro hq
    have hmatch : Matches keys query query := ⟨hq, fun _ _ _ => rfl⟩
    exact hlt.ne (matches_unique hmatch hfirst)
  unfold keyRank
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hzm, hzq⟩
    exact ⟨hzm, hzq.trans hqa⟩
  · rintro ⟨hzm, hza⟩
    refine ⟨hzm, ?_⟩
    by_contra! hqz
    have hlt' : query < z := lt_of_le_of_ne hqz (fun e => hnot (e.symm ▸ hzm))
    exact (Nat.not_lt_of_ge (hleast z hzm hlt')) hza

theorem rank_from_predecessor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer + 1 := by
  obtain ⟨haq, ham, hgreatest⟩ := predecessor_from_matching hfirst hlt hanswer
  have he : keys.filter (· < query) = insert answer (keys.filter (· < answer)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzm, hzq⟩
      have hle := hgreatest z hzm hzq
      rcases lt_or_eq_of_le hle with hl | rfl
      · exact Or.inr ⟨hzm, hl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hzm, hza⟩)
      · exact ⟨ham, haq⟩
      · exact ⟨hzm, hza.trans haq⟩
  unfold keyRank
  rw [he, Finset.card_insert_of_notMem]
  simp

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_bit (positions : List ℕ) (bit : ℕ → Bool) (j : ℕ) :
    (project positions bit).testBit j = (positions[j]?.map bit).getD false := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  have h := pack_testBit 1 (positions.map fun i => if bit i then 1 else 0) hbound j 0 (by decide)
  simp only [Nat.one_mul, Nat.add_zero] at h
  unfold project
  rw [h, List.getElem?_map]
  cases hp : positions[j]? with
  | none => simp
  | some i =>
    cases hi : bit i <;> simp [hi]

theorem project_bound (positions : List ℕ) (bit : ℕ → Bool) :
    project positions bit < 2 ^ positions.length := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  simpa only [project, one_mul, List.length_map] using pack_bound 1 _ hbound

theorem rowMatches_iff (query branch care : ℕ) :
    rowMatches query branch care ↔
      ∀ i, care.testBit i = true → query.testBit i = branch.testBit i := by
  constructor
  · intro hm i hi
    have h := congrArg (fun u : ℕ => u.testBit i) hm
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.and_true] at h
    cases hq : query.testBit i <;> cases hb : branch.testBit i <;> simp_all
  · intro hm
    unfold rowMatches
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hc : care.testBit i
    · simp
    · rw [hm _ hc]
      cases branch.testBit i <;> rfl

open Classical in
/-- Only columns that can be tested by some row need to survive
compression. Extra columns and reordered columns are also valid. -/
theorem project_rowMatches {keys : Finset ℕ} {query key : ℕ} {positions : List ℕ}
    (hcols : ∀ i, Cares keys key i → i ∈ positions) :
    rowMatches (project positions query.testBit) (project positions key.testBit)
      (project positions fun i => decide (Cares keys key i)) ↔
      ∀ i, Cares keys key i → query.testBit i = key.testBit i := by
  rw [rowMatches_iff]
  constructor
  · intro h i hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hcols i hi)
    have hj' : positions[j]? = some i := (List.getElem?_eq_getElem hj).trans (congrArg some he)
    have hr := h j (by simpa [project_bit, hj'] using hi)
    simpa [project_bit, hj'] using hr
  · intro h j hj
    simp only [project_bit] at hj ⊢
    cases he : positions[j]? with
    | none => simp [he] at hj
    | some i =>
      simp [he] at hj ⊢
      exact h i hj

open Classical in
theorem projected_key_match {keys : Finset ℕ} {query key : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hk : key ∈ keys) :
    rowMatches (project columns query.testBit) (project columns key.testBit)
      (project columns fun j => decide (Cares keys key j)) ↔ Matches keys query key := by
  rw [project_rowMatches (hc key hk)]
  constructor
  · intro h
    exact ⟨hk, fun z hz hne => h _ ⟨z, hz, hne, rfl⟩⟩
  · intro h i hi
    obtain ⟨z, hz, hne, rfl⟩ := hi
    exact h.2 z hz hne

open Classical in
/-- The prefix block can be marked with one wildcard comparison after
masking out the columns at or below the pivot. -/
theorem project_prefix_match {keys : Finset ℕ} {first key pivot : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project columns first.testBit) (project columns key.testBit)
        (project columns (fun i => decide (Cares keys key i)) &&&
          project columns (fun i => decide (pivot < i))) ↔
      agreeAbove first key pivot := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro h bit hbit hcare
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hc key hk bit hcare)
    have hi' : columns[i]? = some bit :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he)
    have hb : ((project columns (fun j => decide (Cares keys key j)) &&&
        project columns (fun j => decide (pivot < j))).testBit i) = true := by
      simp [Nat.testBit_and, project_bit, hi', hbit, hcare]
    simpa [project_bit, hi'] using h i hb
  · intro h i hi
    simp only [Nat.testBit_and, project_bit] at hi ⊢
    cases he : columns[i]? with
    | none => simp [he] at hi
    | some bit =>
      simp [he] at hi ⊢
      exact h bit hi.2 hi.1

set_option maxHeartbeats 950000 in
open Classical in
/-- The packed matching routine on projected rows returns a key that
follows the query's compressed-trie path. The stored key list may be
in any order. This contract assumes the query projection as input. -/
theorem match_projected_keys {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (query : ℕ) (hkeys : keys ≠ [])
    (hcols : Covers keys.toFinset columns)
    (hwidth : columns.length + 1 ≤ w) (hfit : (columns.length + 1) * keys.length ≤ w) :
    let r := columns.length + 1
    let q := project columns query.testBit
    let branches := keys.map (fun key => project columns key.testBit)
    let cares := keys.map (fun key => project columns fun i => decide (Cares keys.toFinset key i))
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w q))).setReg 1
      (.word (BitVec.ofNat w (pack r branches)))).setReg 2
      (.word (BitVec.ofNat w (pack r cares)))).setReg 3
      (.word (BitVec.ofNat w (ones r keys.length)))).setReg 4
      (.word (BitVec.ofNat w (guards r keys.length)))).setReg 5 (.word (BitVec.ofNat w r))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧
        Matches keys.toFinset query keys[i] := by
  intro r q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hb : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns key.testBit
  have hc : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns (fun i => decide (Cares keys.toFinset key i))
  have hq : q < 2 ^ (r - 1) := by simpa [r, q] using project_bound columns query.testBit
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset query keys[i] := by
    have hk : keys[i] ∈ keys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have he := projected_key_match (query := query) hcols hk
    have hb' : bs[i]? = some (project columns keys[i].testBit) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc' : cs[i]? = some (project columns fun j => decide (Cares keys.toFinset keys[i] j)) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb', hc']
    constructor
    · rintro ⟨b, c, hbk, hck, h⟩
      have eb := Option.some.inj hbk
      have ec := Option.some.inj hck
      exact he.mp (eb.symm ▸ ec.symm ▸ h)
    · intro h
      exact ⟨_, _, rfl, rfl, he.mpr h⟩
  have hrap : 0 < r := by dsimp [r]; omega
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ bs.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧
        (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, hbs] using
      matchRows_correct junk ω m r q bs cs hrap hwidth (by simpa only [hbs] using hfit)
        (hbs.trans hcs.symm) hq hb hc
  obtain ⟨hh, hs, hn, hc', k, hk, hout, hmax, hfound⟩ := hspec
  have hkbound : k ≤ keys.length := hbs ▸ hk
  have hnonempty : keys.toFinset.Nonempty := by
    have hp : 0 < keys.length := List.length_pos_iff.mpr hkeys
    exact ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩
  obtain ⟨key, hm⟩ := exists_match keys.toFinset hnonempty query
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm.1)
  have hmi : Matches keys.toFinset query keys[i] := by simpa only [he] using hm
  have hik := hmax i ((hrow i hi).mpr hmi)
  have hkp : 0 < k := (Nat.zero_le i).trans_lt hik
  have hkidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hkbound
  have heq : k = k - 1 + 1 := (Nat.sub_add_cancel hkp).symm
  have hout' := congrArg (BitVec.ofNat w) heq
  exact ⟨hh, hs, hn, hc', k - 1, hkidx, hout.trans (congrArg Val.word hout'),
    (hrow _ hkidx).mp (hfound hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_mul_map (width factor : ℕ) (xs : List ℕ) :
    factor * pack width xs = pack width (xs.map (factor * ·)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack, List.map_cons, ← ih]
    ring

private theorem scatter_product_bound (width offset x : ℕ) (hfit : 2 * offset ≤ width)
    (hx : x < 2 ^ offset) (p : ℕ) : x * 2 ^ (offset - p) < 2 ^ width := by
  calc
    x * 2 ^ (offset - p) < 2 ^ offset * 2 ^ (offset - p) :=
      Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ (offset + (offset - p)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first multiplication of the final reordering step. Every selected
input bit is moved into the low position of its own wide guard field. -/
def scatterBits (width offset x : ℕ) (positions : List ℕ) : ℕ :=
  ((x * pack width (positions.map fun p => 2 ^ (offset - p))) >>> offset) &&&
    ones width positions.length

/-- The scattered word is a fieldwise representation of the selected bits,
in exactly the order given by the positions list. -/
theorem scatterBits_correct (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    scatterBits width offset x positions =
      pack width (positions.map fun p => if x.testBit p then 1 else 0) := by
  let multipliers := positions.map (fun p => 2 ^ (offset - p))
  let products := positions.map (fun p => x * 2 ^ (offset - p))
  let bits := positions.map (fun p => if x.testBit p then 1 else 0)
  have hmul : x * pack width multipliers = pack width products := by
    simp only [pack_mul_map, multipliers, products, List.map_map, Function.comp_def]
  have hproducts : ∀ a ∈ products, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact scatter_product_bound width offset x hfit hx p
  have hbits : ∀ a ∈ bits, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h : 1 < 2 ^ width := Nat.one_lt_two_pow (by omega)
    split <;> omega
  have hones : ∀ a ∈ List.replicate positions.length 1, a < 2 ^ width := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.one_lt_two_pow (by omega)
  change ((x * pack width multipliers) >>> offset) &&& ones width positions.length =
    pack width bits
  rw [hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ (by omega)
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  have maskBit : (ones width positions.length).testBit (width * j + t) =
      ((List.replicate positions.length 1)[j]?.getD 0).testBit t :=
    pack_testBit width _ hones j t ht
  rw [hi, Nat.testBit_and, maskBit, pack_testBit _ _ hbits j t ht,
    List.getElem?_replicate]
  by_cases hj : j < positions.length
  · simp only [if_pos hj, Option.getD_some, bits, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some]
    by_cases ht0 : t = 0
    · rw [ht0, Nat.add_zero, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight]
      rw [Nat.add_comm offset, pack_testBit width products hproducts j offset hoffset]
      simp only [products, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have hp := hpositions _ (List.getElem_mem hj)
      have hsub : offset - (offset - positions[j]) = positions[j] := by omega
      have hle : offset - positions[j] ≤ offset := Nat.sub_le _ _
      simp only [hle, decide_true, Bool.true_and, hsub]
      cases x.testBit positions[j] <;> rfl
    · have h0 : Nat.testBit 1 t = false := by
        exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht0)
      rw [h0, Bool.and_false]
      cases x.testBit positions[j] <;> simp [h0]
  · simp [hj, bits]

/-- The registers contain the packed input, the packed multiplier, the
target bit offset, and the repeated low-bit mask. -/
def scatterPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem scatterPackedBits_eval (w width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let factor := pack width (positions.map fun p => 2 ^ (offset - p))
    ((W x * W factor) >>> (W offset).toNat) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
  intro W factor
  have hfactor : factor = pack width (positions.map fun p => 2 ^ (offset - p)) := rfl
  have hprod : x * factor < 2 ^ w := by
    rw [hfactor]
    rw [pack_mul_map, List.map_map]
    have hbound : ∀ a ∈ positions.map (fun p => x * 2 ^ (offset - p)), a < 2 ^ width := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact scatter_product_bound width offset x hfit hx p
    have hl := pack_bound width _ hbound
    simp only [List.length_map] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) hword)
  have ho : offset < 2 ^ w := (hoffset.le.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hshift : (W x * W factor) >>> (W offset).toNat = W ((x * factor) >>> offset) := by
    apply BitVec.eq_of_toNat_eq
    have ht : (x * factor) >>> offset < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hprod
    simp only [W, BitVec.ofNat_mul_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ht]
  have hres : W ((x * factor) >>> offset) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg (BitVec.ofNat w) (scatterBits_correct width offset x positions hoffset hfit hx hpositions)
  rw [hshift, hres]

set_option maxHeartbeats 500000 in
theorem scatterPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W x))).setReg 1 (.word
      (W (pack width (positions.map fun p => 2 ^ (offset - p)))))).setReg 2 (.word (W offset))).setReg 3
      (.word (W (ones width positions.length)))
    let f := run junk scatterPackedBits ω ⟨0, start, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack width (positions.map fun p =>
      if x.testBit p then 1 else 0))) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin := by
  intro W start f
  have hconv := scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions
  simp [f, start, W, run, Function.iterate_succ_apply', step, scatterPackedBits, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_mul_ofNat, hconv]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The indices of the one bits, in the order used by the packed rows. -/
def selectedIndices (flags : List Bool) : Finset ℕ :=
  (Finset.range flags.length).filter (fun i => (flags[i]?.getD false) = true)

theorem mem_selectedIndices {flags : List Bool} {i : ℕ} :
    i ∈ selectedIndices flags ↔ i < flags.length ∧ flags[i]?.getD false = true := by
  simp [selectedIndices]

theorem spreadBits_spec (width : ℕ) (hwidth : 0 < width) (s : Finset ℕ) (i : ℕ) :
    (spreadBits width s).testBit i = true ↔ ∃ j ∈ s, width * j = i := by
  let f := fun j => width * j
  have hinj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hwidth e
  have he : spreadBits width s = ∑ j ∈ s.image f, 2 ^ j := by
    rw [Finset.sum_image hinj.injOn]
    rfl
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    Finset.mem_image]

theorem pack_flag_value (width : ℕ) (hwidth : 0 < width) (flags : List Bool) :
    pack width (flags.map (fun b => if b then 1 else 0)) = spreadBits width (selectedIndices flags) := by
  let xs := flags.map (fun b => if b then 1 else 0)
  have hwidth' : width ≠ 0 := hwidth.ne'
  have hbound : ∀ a ∈ xs, a < 2 ^ width := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    cases b
    · simpa only [Bool.false_eq_true, if_false] using Nat.two_pow_pos width
    · simpa only [if_true] using Nat.one_lt_two_pow hwidth'
  change pack width xs = spreadBits width (selectedIndices flags)
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ hwidth
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  apply Bool.eq_iff_iff.mpr
  rw [hi, pack_testBit _ _ hbound j t ht, spreadBits_spec _ hwidth]
  have htst : (xs[j]?.getD 0).testBit t = true ↔
      j ∈ selectedIndices flags ∧ t = 0 := by
    simp only [xs, List.getElem?_map, mem_selectedIndices]
    by_cases hj : j < flags.length
    · rw [List.getElem?_eq_getElem hj]
      cases flags[j] <;> simp [hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      simp [hj]
  rw [htst]
  constructor
  · rintro ⟨hmem, ht0⟩
    exact ⟨j, hmem, by rw [ht0, Nat.add_zero]⟩
  · rintro ⟨k, hk, he⟩
    have ht0 : t = 0 := by
      have hd := congrArg (· % width) he
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, eq_comm] using hd
    rw [ht0, Nat.add_zero] at he
    have hjk := Nat.eq_of_mul_eq_mul_left hwidth he
    exact ⟨hjk ▸ hk, ht0⟩

/-- Together the two multiplications recover the selected bits in the
specified column order. The inputs can be the already packed bits from
the preceding block-shift stage. -/
theorem reorder_is_projection (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width)
    (hcount : positions.length ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    collectBits width positions.length (scatterBits width offset x positions) =
      FusionTrie.project positions x.testBit := by
  let bits := positions.map x.testBit
  have hwidth : 0 < width := Nat.zero_le offset |>.trans_lt hoffset
  have hlen : bits.length = positions.length := List.length_map _
  have hs : scatterBits width offset x positions = spreadBits width (selectedIndices bits) := by
    rw [scatterBits_correct width offset x positions hoffset hfit hx hpositions]
    simpa only [bits, List.map_map, Function.comp_def] using pack_flag_value width hwidth bits
  have hp : ∀ i ∈ selectedIndices bits, i < positions.length := by
    intro i hi
    exact hlen ▸ (mem_selectedIndices.mp hi).1
  have hproj : FusionTrie.project positions x.testBit = spreadBits 1 (selectedIndices bits) := by
    simpa only [FusionTrie.project, bits, List.map_map, Function.comp_def] using
      pack_flag_value 1 Nat.one_pos bits
  rw [hs, collectBits_correct width positions.length (selectedIndices bits) hwidth hcount hp, hproj]
  simp [spreadBits]

set_option maxHeartbeats 900000 in
theorem reorderPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ) (hoffset : offset < width)
    (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hcount : positions.length ≤ width)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let n := positions.length
    let W := BitVec.ofNat w
    let start := m.putWords 0 [x, pack width (positions.map fun p => 2 ^ (offset - p)),
      offset, ones width n, collector width n, width * (n - 1), 2 ^ n - 1]
    let f := run junk reorderPackedBits ω ⟨0, start, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (W (FusionTrie.project positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro n W start f
  let flags := positions.map x.testBit
  let indices := selectedIndices flags
  let scattered := W (spreadBits width indices)
  have hpos : 0 < width := (Nat.zero_le offset).trans_lt hoffset
  have hlen : flags.length = n := List.length_map _
  have hi : ∀ i ∈ indices, i < n := fun i h => hlen ▸ (mem_selectedIndices.mp h).1
  have hp : n - 1 + 1 = n ∨ n = 0 := by omega
  have hfinal : width * (n - 1) + n ≤ w := by
    rcases hp with he | he
    · have hh : width * (n - 1) + width ≤ w := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
        exact hword
      exact (Nat.add_le_add_left hcount _).trans hh
    · simp [he]
  have hscat : W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) =
      scattered := by
    apply congrArg W
    simpa only [indices, flags, List.map_map, Function.comp_def] using pack_flag_value width hpos flags
  have hprojNat : (∑ i ∈ indices, 2 ^ i) = FusionTrie.project positions x.testBit := by
    have he := pack_flag_value 1 Nat.one_pos flags
    simpa only [indices, flags, List.map_map, Function.comp_def, FusionTrie.project,
      spreadBits, Nat.one_mul] using he.symm
  have hsc := (scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions).trans hscat
  have hcol := (collectPackedBits_eval w width n indices hpos hcount hi hfinal).trans
    (congrArg W hprojNat)
  dsimp only [n, W, scattered] at hsc hcol
  simp [f, start, n, W, run, Function.iterate_succ_apply', step, reorderPackedBits, Mem.setReg,
    Function.update, Mem.putWords, BinOp.eval, -BitVec.toNat_ofNat, hsc, hcol]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem bitSupport_sum_disjoint (s : Finset ℕ) (f : ℕ → ℕ)
    (h : (↑s : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i))) :
    bitSupport (∑ i ∈ s, f i) = s.biUnion (fun i => bitSupport (f i)) := by
  have he : (∑ j ∈ s.biUnion (fun i => bitSupport (f i)), 2 ^ j) = ∑ i ∈ s, f i := by
    rw [Finset.sum_biUnion h]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_toFinset_bitIndices_two_pow (f i)
  rw [← he, bitSupport, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_blockBits {b x i j : ℕ} :
    j ∈ bitSupport (blockBits b x i) ↔ j < b ∧ x.testBit (b * i + j) = true := by
  simp only [blockBits, mem_bitSupport, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff, decide_eq_true_eq, and_comm]

theorem mem_shifted_block {b x i s j : ℕ} :
    j ∈ bitSupport (blockBits b x i <<< s) ↔
      ∃ k < b, x.testBit (b * i + k) = true ∧ k + s = j := by
  rw [bitSupport_shiftLeft, Finset.mem_image]
  simp only [mem_blockBits, and_assoc]

/-- Disjoint shifted supports of the significance mask certify exact
movement of every selected input bit during the first packing stage. -/
theorem sparsePack_testBit (b n mask x p : ℕ) (shift : ℕ → ℕ) (hb : 0 < b)
    (hp : p / b < n) (hmask : mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (sparsePack b n mask x shift).testBit (p % b + shift (p / b)) = x.testBit p := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsubset (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro v hv
    obtain ⟨j, hj, ht, hpos⟩ := mem_shifted_block.mp hv
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at ht
    exact mem_shifted_block.mpr ⟨j, hj, ht.2, hpos⟩
  have hdf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hsubset i) (hsubset j)
  let i := p / b
  let t := p % b
  have ht : t < b := Nat.mod_lt _ hb
  have hpos : b * i + t = p := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have him : i ∈ Finset.range n := Finset.mem_range.mpr hp
  have hv : t + shift i ∈ bitSupport (g i) :=
    mem_shifted_block.mpr ⟨t, ht, hpos.symm ▸ hmask, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [← mem_bitSupport]
  change t + shift i ∈ bitSupport (∑ j ∈ Finset.range n, f j) ↔ _
  rw [bitSupport_sum_disjoint (Finset.range n) f hdf, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hm⟩
    have he : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis hj him hne)) (hsubset j hm) hv
    subst j
    obtain ⟨k, hk, hx, hki⟩ := mem_shifted_block.mp hm
    have heq : k = t := Nat.add_right_cancel hki
    rw [heq, hpos, Nat.testBit_and, hmask, Bool.and_true] at hx
    exact hx
  · intro hx
    refine ⟨i, him, mem_shifted_block.mpr ⟨t, ht, ?_, rfl⟩⟩
    rw [hpos, Nat.testBit_and, hx, hmask, Bool.and_self]

/-- Exact projection after the three multiply-and-mask stages. The
shifted supports need only be disjoint for the significance mask,
so the same shifts work for every query. -/
theorem three_stage_projection (b n mask x width offset : ℕ) (shift : ℕ → ℕ)
    (positions : List ℕ) (hb : 0 < b)
    (hpos : ∀ p ∈ positions, p / b < n ∧ mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hoffset : offset < width) (hr : 2 * offset ≤ width)
    (hcard : positions.length ≤ width)
    (hpacked : sparsePack b n mask x shift < 2 ^ offset)
    (hmove : ∀ p ∈ positions, p % b + shift (p / b) ≤ offset) :
    let moved := positions.map (fun p => p % b + shift (p / b))
    let packed := sparsePack b n mask x shift
    collectBits width positions.length (scatterBits width offset packed moved) =
      FusionTrie.project positions x.testBit := by
  intro moved packed
  have hlen : moved.length = positions.length := List.length_map _
  have hmoved : ∀ j ∈ moved, j ≤ offset := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact hmove p hp
  rw [← hlen, reorder_is_projection width offset packed moved hoffset hr
    (hlen.symm ▸ hcard) hpacked hmoved]
  simp only [FusionTrie.project, moved, List.map_map, Function.comp_def]
  apply congrArg (pack 1)
  apply List.map_congr_left
  intro p hp
  have h := hpos p hp
  rw [sparsePack_testBit b n mask x p shift hb h.1 h.2 hdis]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem blockBits_lt (b x i : ℕ) : blockBits b x i < 2 ^ b := by
  unfold blockBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_blockBits (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (b * n)) :
    pack b ((List.range n).map (blockBits b x)) = x := by
  let xs := (List.range n).map (blockBits b x)
  have hxs : ∀ z ∈ xs, z < 2 ^ b := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact blockBits_lt _ _ _
  change pack b xs = x
  apply Nat.eq_of_testBit_eq
  intro v
  let j := v / b
  let t := v % b
  have ht : t < b := Nat.mod_lt _ hb
  have hv : v = b * j + t := (Nat.mod_add_div v b).symm.trans (Nat.add_comm _ _)
  rw [hv, pack_testBit b xs hxs j t ht]
  by_cases hj : j < n
  · have hlen : j < (List.range n).length := by simpa using hj
    simp only [xs, List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_range,
      Option.map_some, Option.getD_some, blockBits, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.and_true]
  · have hlen : (List.range n).length ≤ j := by simpa using Nat.le_of_not_gt hj
    have hle : b * n ≤ b * j + t :=
      (Nat.mul_le_mul_left b (Nat.le_of_not_gt hj)).trans (Nat.le_add_right _ _)
    have hp : x < 2 ^ (b * j + t) := hx.trans_le (Nat.pow_le_pow_right (by decide) hle)
    simp only [xs, List.getElem?_map, List.getElem?_eq_none hlen, Option.map_none, Option.getD_none,
      Nat.zero_testBit, Nat.testBit_lt_two_pow hp]

/-- Combining adjacent blocks is exactly a raw word split at twice the
individual block width. -/
theorem pairedBlocks_of_word (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (2 * b * n)) :
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) = x := by
  calc
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) =
      pack (2 * b) ((List.range n).map (blockBits (2 * b) x)) := by
        unfold pairedBlocks
        apply congrArg (pack (2 * b))
        apply List.map_congr_left
        intro i hi
        have h₁ : b * (2 * i) = 2 * b * i := by ring
        have h₂ : b * (2 * i + 1) = 2 * b * i + b := by ring
        simp only [blockBits, h₁, h₂, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        let B := 2 ^ b
        let z := x / 2 ^ (2 * b * i)
        change B * (z / B % B) + z % B = z % 2 ^ (2 * b)
        rw [two_mul b, pow_add]
        change B * (z / B % B) + z % B = z % (B * B)
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd z (dvd_mul_right B B)]
        exact Nat.div_add_mod _ _
    _ = x := pack_blockBits _ _ _ (by omega) hx

theorem sum_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f (2 * i)) + (∑ i ∈ Finset.range n, f (2 * i + 1)) =
      ∑ i ∈ Finset.range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ac_rfl

/-- The two convolution sums are the even and odd terms of the same
sparse packing. Neither parity requires a traversal at query time. -/
theorem parity_sums_sparsePack (b n mask x : ℕ) (shift : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i) * 2 ^ shift (2 * i)) +
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i + 1) * 2 ^ shift (2 * i + 1)) =
    sparsePack b (2 * n) mask x shift := by
  simpa only [sparsePack, Nat.shiftLeft_eq] using
    sum_pairs n (fun i => blockBits b (x &&& mask) i * 2 ^ shift i)

theorem sparsePack_bound {b n mask x offset : ℕ} (shift : ℕ → ℕ)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hshift : ∀ i < n, b + shift i ≤ offset) :
    sparsePack b n mask x shift < 2 ^ offset := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsub (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro j hj
    obtain ⟨p, hp, hb, he⟩ := mem_shifted_block.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hb
    exact mem_shifted_block.mpr ⟨p, hp, hb.2, he⟩
  have hf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) :=
    fun i hi j hj hne => (hdis hi hj hne).mono (hsub i) (hsub j)
  have hsup : ∀ v ∈ bitSupport (sparsePack b n mask x shift), v < offset := by
    intro v hv
    change v ∈ bitSupport (∑ i ∈ Finset.range n, f i) at hv
    rw [bitSupport_sum_disjoint _ _ hf, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hm⟩ := hv
    obtain ⟨t, ht, _, rfl⟩ := mem_shifted_block.mp hm
    have hs := hshift i (Finset.mem_range.mp hi)
    omega
  have he : sparsePack b n mask x shift % 2 ^ offset = sparsePack b n mask x shift := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases hi : (sparsePack b n mask x shift).testBit i with
    | false => simp
    | true => simp [hsup i (mem_bitSupport.mpr hi)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

def offsetConfig {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  { c with pc := base + c.pc }

private theorem lookup_relocated (pre code post : Program) (pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.relocated pre.length) ++ post)[pre.length + pc]? =
      code[pc]?.map (Instr.relocated pre.length) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hm : pc < (code.map (Instr.relocated pre.length)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hm, List.getElem?_map]

/-- A relocated instruction has exactly the same register and heap
effect with or without surrounding code. -/
theorem step_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (hpc : c.status = .running → c.pc < code.length) :
    step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  rcases c with ⟨pc, mem, status⟩
  by_cases hc : status = .running
  · subst status
    have hp : pc < code.length := hpc rfl
    have hf := lookup_relocated pre code post pc hp
    have lookup : code[pc]? = some code[pc] := List.getElem?_eq_getElem hp
    rw [lookup, Option.map_some] at hf
    simp only [step, offsetConfig, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, hf, lookup]
    cases code[pc] <;> simp only [Instr.relocated, Nat.add_assoc]
    all_goals repeat first | rfl | (split <;> (try simp_all [Nat.add_assoc]))
  · simp [step, hc, offsetConfig]

/-- Run a verified fragment inside a larger program, as long as its
running states remain in the fragment. -/
theorem run_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hpc : ∀ k < n, (run junk code ω c k).status = .running →
      (run junk code ω c k).pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
      (run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω (offsetConfig pre.length c) n) =
      offsetConfig pre.length (step junk code ω (run junk code ω c n))
    rw [ih (fun k hk => hpc k (hk.trans (Nat.lt_succ_self _)))]
    exact step_relocated junk ω pre code post (run junk code ω c n) (hpc n (Nat.lt_succ_self _))


private theorem lookup_linked (pre code post : Program) (r dst pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.linked pre.length r dst) ++ post)[pre.length + pc]? =
      some (Instr.linked pre.length r dst code[pc]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hmap : pc < (code.map (Instr.linked pre.length r dst)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hmap, List.getElem?_map,
    List.getElem?_eq_getElem hpc]
  rfl

theorem step_linked_before_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hbefore : (step junk code ω c).status ≠ .halted) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  by_cases hr : c.status = .running
  · have old := List.getElem?_eq_getElem hp
    have hnot : code[c.pc] ≠ .halt := by
      intro hh
      exact hbefore (by simp [step, hr, old, hh])
    have hlink : Instr.linked pre.length r dst code[c.pc] = Instr.relocated pre.length code[c.pc] := by
      cases he : code[c.pc] with
      | halt => exact False.elim (hnot he)
      | _ => rfl
    have new := lookup_linked pre code post r dst c.pc hp
    have relocated := lookup_relocated pre code post c.pc hp
    rw [old, Option.map_some] at relocated
    have same : step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) =
        step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
          (offsetConfig pre.length c) := by
      simp only [step, offsetConfig, new, hlink, relocated]
    exact same.trans (step_relocated junk ω pre code post c (fun _ => hp))
  · simp [step, offsetConfig, hr]

theorem step_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hrun : c.status = .running) (hretn : (step junk code ω c).status = .halted)
    (hreg : c.mem.regs r ≠ .word 0) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) = ⟨dst, (step junk code ω c).mem, .running⟩ := by
  have old := List.getElem?_eq_getElem hp
  obtain ⟨ins, hins⟩ : ∃ ins, code[c.pc]? = some ins := ⟨code[c.pc], old⟩
  have hh : ins = .halt := by
    cases ins <;> simp [step, hrun, hins] at hretn ⊢
    all_goals repeat first | (solve | simp_all) | split at hretn
  subst ins
  have hi : code[c.pc] = .halt := Option.some.inj (old.symm.trans hins)
  have new := lookup_linked pre code post r dst c.pc hp
  rw [hi] at new
  simp only [step, offsetConfig, hrun, ne_eq, eq_self, not_true_eq_false, ↓reduceIte,
    hins, new, Instr.linked, if_neg hreg]

/-- Execute an independently verified fragment up to its first halt.
The linked version returns to the caller at that step with the same
memory, register values, and coin position. -/
theorem run_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (n : ℕ)
    (hpc : ∀ k ≤ n, (run junk code ω c k).pc < code.length)
    (hrun : ∀ k ≤ n, (run junk code ω c k).status = .running)
    (hhalt : (run junk code ω c (n + 1)).status = .halted)
    (hreg : (run junk code ω c n).mem.regs r ≠ .word 0) :
    run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) (n + 1) =
      ⟨dst, (run junk code ω c (n + 1)).mem, .running⟩ := by
  have heq (k : ℕ) (hk : k ≤ n) :
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) k =
        offsetConfig pre.length (run junk code ω c k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
            (offsetConfig pre.length c) k) =
          offsetConfig pre.length (step junk code ω (run junk code ω c k))
      rw [ih (Nat.le_of_succ_le hk)]
      exact step_linked_before_return junk ω pre code post r dst _ (hpc k (Nat.le_of_succ_le hk))
        (by
          have hh := hrun (k + 1) hk
          simp only [run, Function.iterate_succ_apply'] at hh
          rw [show (step junk code ω (run junk code ω c k)).status = .running from hh]
          decide)
  simp only [run, Function.iterate_succ_apply']
  change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
    (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
      (offsetConfig pre.length c) n) =
      ⟨dst, (step junk code ω (run junk code ω c n)).mem, .running⟩
  rw [heq n le_rfl]
  refine step_linked_return junk ω pre code post r dst _ (hpc n le_rfl) (hrun n le_rfl) ?_ hreg
  simpa only [run, Function.iterate_succ_apply'] using hhalt

/-- The ordinary fall-through and every branch destination stay inside
the fragment until it executes an explicit halt. -/
def Instr.inside (len pc : ℕ) : Instr → Prop
  | .halt => True
  | .bnz _ dst => pc + 1 < len ∧ dst < len
  | _ => pc + 1 < len

def ClosedFragment (code : Program) : Prop :=
  ∀ (pc : ℕ) (h : pc < code.length), code[pc].inside code.length pc

/-- Registers changed by an instruction. Heap writes do not change any
register except the destination of allocation. -/
def Instr.destination : Instr → Option ℕ
  | .const d _ | .mov d _ | .bin _ d _ _ | .msb d _ | .eq d _ _ | .load d _ _ |
    .alloc d _ | .unif d _ => some d
  | _ => none

def PrivateRegister (code : Program) (r : ℕ) : Prop :=
  ∀ ins ∈ code, ins.destination ≠ some r

private theorem step_inside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} (hsafe : ClosedFragment code) (c : Config w) (h : c.pc < code.length) :
    (step junk code ω c).pc < code.length := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    change pc < code.length at h
    obtain ⟨ins, old⟩ : ∃ ins, code[pc]? = some ins := ⟨code[pc], List.getElem?_eq_getElem h⟩
    have hi : code[pc] = ins := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans old)
    have hc := hsafe pc h
    rw [hi] at hc
    cases ins <;> simp [step, old, Instr.inside] at hc ⊢
    all_goals repeat first | exact h | exact hc | exact hc.1 | exact hc.2 | split
  · simpa [step, hr] using h

theorem run_closed_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hsafe : ClosedFragment code) (hc : c.pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  apply run_relocated
  have hpos (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  exact fun k _ _ => hpos k

private theorem step_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) :
    (step junk code ω c).mem.regs r = c.mem.regs r := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    cases h : code[pc]? with
    | none => simp [step, h]
    | some ins =>
      have hd := hreg ins (List.mem_of_getElem? h)
      cases ins <;> simp [step, h, Instr.destination] at hd ⊢
      all_goals repeat first | rfl | (solve | simp [Mem.setReg, Ne.symm hd, Function.update]) | split
  · simp [step, hr]

theorem run_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) (k : ℕ) :
    (run junk code ω c k).mem.regs r = c.mem.regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply']
    exact (step_private_register junk ω hreg _).trans ih

private theorem run_stops_permanently {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (code : Program) (c : Config w) (hc : c.status ≠ .running) (n : ℕ) :
    run junk code ω c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk code ω (run junk code ω c n) = c
    rw [ih]
    simp [step, hc]

/-- A closed fragment that halts can be linked from its proven standalone
contract. No instruction in the fragment may write the reserved register. -/
theorem link_halting_fragment {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst T : ℕ) (c : Config w)
    (hpc : c.pc < code.length) (hc : c.status = .running)
    (hsafe : ClosedFragment code) (hpriv : PrivateRegister code r)
    (hnonzero : c.mem.regs r ≠ .word 0) (hhalt : (run junk code ω c T).status = .halted) :
    ∃ t ≤ T,
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) t =
        ⟨dst, (run junk code ω c T).mem, .running⟩ := by
  let H : Halts junk code ω c := ⟨T, hhalt⟩
  let t := Nat.find H
  have htime : t ≤ T := Nat.find_min' H hhalt
  have hfix : (run junk code ω c t).status = .halted := Nat.find_spec H
  have hrun (k : ℕ) (hk : k < t) : (run junk code ω c k).status = .running := by
    let ck := run junk code ω c k
    by_contra hn
    have hsplit : run junk code ω c t = run junk code ω ck (t - k) := by
      have hsum : k + (t - k) = t := by omega
      conv_lhs => rw [← hsum]
      simp only [ck, run, Function.iterate_add_apply, Nat.add_comm k (t - k)]
    rw [hsplit, run_stops_permanently junk ω code ck hn] at hfix
    exact Nat.not_le_of_lt hk (Nat.find_min' H hfix)
  have hpc' (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hpc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  have hfinal : (run junk code ω c t).mem = (run junk code ω c T).mem := by
    have hsum : t + (T - t) = T := by omega
    conv_rhs => rw [← hsum]
    have hstep : run junk code ω c (t + (T - t)) =
        run junk code ω (run junk code ω c t) (T - t) := by
      simp only [run, Function.iterate_add_apply, Nat.add_comm t (T - t)]
    have hstop : (run junk code ω c t).status ≠ .running := by rw [hfix]; decide
    rw [hstep, run_stops_permanently junk ω code (run junk code ω c t) hstop]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by
    intro hzero
    rw [hzero] at hfix
    have hzero' : c.status = .halted := hfix
    rw [hc] at hzero'
    contradiction)
  refine ⟨t, htime, ?_⟩
  rw [← hfinal]
  have hh : (run junk code ω c (k + 1)).status = .halted := by simpa only [hk] using hfix
  simpa only [hk, Nat.succ_eq_add_one] using run_linked_return junk ω pre code post r dst c k
    (fun j _ => hpc' j) (fun j hj => hrun j (by omega)) hh
    (fun Hzero => hnonzero ((run_private_register junk ω hpriv c k).symm.trans Hzero))

end DynStrings.Supplement


namespace DynStrings.Supplement

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

/-- Finite check of branch destinations and the reserved return register. -/
def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  ((List.range code.length).all fun pc =>
    match code[pc]? with
    | some ins => decide (ins.inside code.length pc)
    | none => false) &&
  (code.all fun ins => decide (ins.destination ≠ some ret))

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  unfold checkLinkedFragment at h
  obtain ⟨hpc, hreg⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro pc hk
    have he := List.all_eq_true.mp hpc pc (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk] at he
    exact of_decide_eq_true he
  · intro ins hi
    exact of_decide_eq_true (List.all_eq_true.mp hreg ins hi)

/-- The compositional time and state certificate of a linked sequence.
Every individual run is the corresponding verified standalone fragment. -/
inductive FragmentSequenceTrace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ) :
    List Program → ℕ → Mem w → Mem w → Prop where
  | nil (m : Mem w) : FragmentSequenceTrace junk ω ret [] 0 m m
  | cons {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
      (hpc : 0 < code.length) (closed : ClosedFragment code)
      (priv : PrivateRegister code ret) (hreg : m.regs ret ≠ .word 0)
      (halting : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
      (tail : FragmentSequenceTrace junk ω ret rest T
        (run junk code ω ⟨0, m, .running⟩ t).mem out) :
      FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out

theorem FragmentSequenceTrace.consChecked {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragment_sound h
  exact .cons hne hpc hreg hret hs tail

/-- A trace can be linked through any nonzero register that its
fragments never write. The standalone runs themselves are unchanged. -/
theorem FragmentSequenceTrace.retarget {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret nextRet : ℕ} {codes : List Program} {T : ℕ} {m out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m out)
    (hframe : ∀ code ∈ codes, PrivateRegister code nextRet)
    (hret : m.regs nextRet ≠ .word 0) :
    FragmentSequenceTrace junk ω nextRet codes T m out := by
  induction tr with
  | nil m => exact .nil m
  | @cons code rest m out t T hp hc _ _ hh tail ih =>
    have hcode := hframe code (by simp)
    have hafter : (run junk code ω ⟨0, m, .running⟩ t).mem.regs nextRet ≠ .word 0 := by
      rw [run_private_register junk ω hcode]
      exact hret
    have htail : ∀ p ∈ rest, PrivateRegister p nextRet :=
      fun p hp => hframe p (List.mem_cons_of_mem _ hp)
    exact .cons hp hc hcode hret hh (ih htail hafter)

theorem run_add_steps {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem FragmentSequenceTrace.link {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out)
    (pre post : Program) :
    let fragment := linkSequence ret pre.length codes
    ∃ s ≤ T, run junk (pre ++ fragment ++ post) ω ⟨pre.length, m, .running⟩ s =
      ⟨pre.length + fragment.length, out, .running⟩ := by
  induction trace generalizing pre with
  | nil m =>
    exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons code rest m out t T hp hs hr hreg hhalt tail ih =>
    let head := code.map (Instr.linked pre.length ret (pre.length + code.length))
    let pr := pre ++ head
    let suffix := linkSequence ret pr.length rest
    have hprefix : pr.length = pre.length + code.length := by simp [pr, head]
    obtain ⟨a, ha, hrun⟩ := link_halting_fragment junk ω pre code (suffix ++ post)
      ret (pre.length + code.length) t ⟨0, m, .running⟩ hp rfl hs hr hreg hhalt
    have hrun' : run junk ((pr ++ suffix) ++ post) ω ⟨pre.length, m, .running⟩ a =
        ⟨pr.length, (run junk code ω ⟨0, m, .running⟩ t).mem, .running⟩ := by
      simpa only [List.append_assoc, offsetConfig, Nat.add_zero, pr, head, hprefix] using hrun
    obtain ⟨b, hb, htail⟩ := ih pr
    have hbody : linkSequence ret pre.length (code :: rest) = head ++ suffix := by
      dsimp only [linkSequence, suffix]
      rw [hprefix]
    have hfinal : pr.length + suffix.length =
        pre.length + (linkSequence ret pre.length (code :: rest)).length := by
      rw [hbody]
      simp only [pr, List.length_append, Nat.add_assoc]
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    have hjoin : pre ++ linkSequence ret pre.length (code :: rest) ++ post =
        pr ++ suffix ++ post := by
      rw [hbody]
      simp only [pr, List.append_assoc]
    rw [hjoin, run_add_steps, hrun', ← hfinal]
    exact htail

/-- Check that every register written by a fragment is below the boundary. -/
def writesBelow (code : Program) (bound : ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun i => decide (i < bound))).getD true

theorem writesBelow_private {code : Program} {bound r : ℕ}
    (h : writesBelow code bound = true) (hr : bound ≤ r) :
    PrivateRegister code r := by
  intro ins hi he
  have ht := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at ht
  exact Nat.not_lt_of_ge hr ht

theorem run_preserves_high {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {bound : ℕ} (h : writesBelow code bound = true)
    (c : Config w) (t : ℕ) (r : ℕ) (hr : bound ≤ r) :
    (run junk code ω c t).mem.regs r = c.mem.regs r :=
  run_private_register junk ω (writesBelow_private h hr) c t

/-- A finite write-set check supplies frame conditions even for routines
with occasional writes to high registers. -/
def writesAmong (code : Program) (registers : List ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun j => decide (j ∈ registers))).getD true

theorem run_preserves_outside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {registers : List ℕ} (h : writesAmong code registers = true)
    (start : Config w) (t j : ℕ) (hj : j ∉ registers) :
    (run junk code ω start t).mem.regs j = start.mem.regs j := by
  apply run_private_register junk ω _ start t
  intro ins hi he
  have hc := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at hc
  exact hj hc

theorem run_stable {w : ℕ} (junk : ℕ → ℕ → BitVec w) (code : Program) (ω : Coins)
    (c : Config w) (h : c.status ≠ .running) (t : ℕ) :
    run junk code ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add_steps, ih]
    simpa only [run, Function.iterate_one] using (show step junk code ω c = c by simp [step, h])


theorem FragmentSequenceTrace.append {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins} {ret : ℕ}
    {codes next : List Program} {T U : ℕ} {m mid out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m mid)
    (tail : FragmentSequenceTrace junk ω ret next U mid out) :
    FragmentSequenceTrace junk ω ret (codes ++ next) (T + U) m out := by
  induction tr with
  | nil m => simpa using tail
  | cons hp hs hpriv hreg hhalt tail₁ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons hp hs hpriv hreg hhalt (ih tail)

/-- Add a final halt and pad the time bound of an independently
verified sequence at any program address. -/
theorem FragmentSequenceTrace.haltAt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (pre : Program) :
    let body := linkSequence ret pre.length codes
    run junk (pre ++ body ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
      ⟨pre.length + body.length, out, .halted⟩ := by
  intro body
  let code := pre ++ body
  obtain ⟨s, hs, he⟩ := trace.link junk ω ret pre [.halt]
  have hstep : step junk (code ++ [.halt]) ω ⟨code.length, out, .running⟩ =
      ⟨code.length, out, .halted⟩ := by
    have hi : (code ++ [.halt])[code.length]? = some .halt := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp [step, hi]
  have he' : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ s =
      ⟨code.length, out, .running⟩ := by
    simpa only [code, List.length_append, body] using he
  have hrun : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (s + 1) =
      ⟨code.length, out, .halted⟩ := by
    rw [run_add_steps, he']
    exact hstep
  change run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
    ⟨pre.length + body.length, out, .halted⟩
  rw [show T + 1 = (s + 1) + ((T + 1) - (s + 1)) by omega, run_add_steps, hrun,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
  simp only [code, List.length_append]

theorem FragmentSequenceTrace.halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) :
    let code := linkSequence ret 0 codes
    run junk (code ++ [.halt]) ω ⟨0, m, .running⟩ (T + 1) =
      ⟨code.length, out, .halted⟩ := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using trace.haltAt junk ω ret []

end DynStrings.Supplement


namespace DynStrings.Supplement

namespace FusionFields

attribute [local irreducible] run

open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.first_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 ((x &&& L.mask) :: L.firstWords)
    let f := run junk packMaskedBlocks ω ⟨0, s, .running⟩ 12
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let u := x &&& L.mask
  let b := L.blockWidth
  let n := L.pairs
  let f0 := fun i => blockBits b u (2 * i)
  let f1 := fun i => blockBits b u (2 * i + 1)
  let g0 := fun i => 2 ^ L.shift (2 * i)
  let g1 := fun i => 2 ^ L.shift (2 * i + 1)
  let B := 2 ^ b - 1
  let G := 2 ^ L.maxShift
  have hu : u < 2 ^ (2 * b * n) := Nat.and_lt_two_pow _ h.mask_fit
  have hpair := pairedBlocks_of_word b n u h.block_pos hu
  have hf0 (i : ℕ) : f0 i ≤ B := by
    have t : f0 i < 2 ^ b := by
      dsimp only [f0, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hf1 (i : ℕ) : f1 i ≤ B := by
    have t : f1 i < 2 ^ b := by
      dsimp only [f1, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hg0 (i : ℕ) (hi : i < n) : g0 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hg1 (i : ℕ) (hi : i < n) : g1 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hB : B < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hG : G < 2 ^ b := Nat.pow_lt_pow_right (by decide) h.maxShift_lt
  let input := pairedBlocks b n f0 f1
  let mult := pairedBlocks b n (fun i => g0 (n - 1 - i)) (fun i => g1 (n - 1 - i))
  let expected := m.putWords 0 [input, mult, evenBlockMask b n, b, 2 * b * (n - 1), 2 ^ (2 * b) - 1]
  let v := run junk packMaskedBlocks ω ⟨0, expected, .running⟩ 12
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w ((∑ i ∈ Finset.range n, f0 i * g0 i) +
        ∑ i ∈ Finset.range n, f1 i * g1 i)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    packMaskedBlocks_correct junk ω m b n f0 g0 f1 g1 B G B G h.block_pos h.pairs_pos
      (fun i _ => hf0 i) hg0 (fun i _ => hf1 i) hg1 hB hG hB hG h.carry_bound h.input_fit
  have hsum : (∑ i ∈ Finset.range n, f0 i * g0 i) + (∑ i ∈ Finset.range n, f1 i * g1 i) =
      L.packed x := parity_sums_sparsePack b n L.mask x L.shift
  have hpair' : input = u := hpair
  have hstart : expected = s := by
    dsimp only [expected, s, ProjectionLayout.firstWords]
    rw [hpair'] <;> rfl
  have hrun : v = f := congrArg
    (fun mem => run junk packMaskedBlocks ω ⟨0, mem, .running⟩ 12) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) hsum), hout.2.2⟩

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.second_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 (L.packed x :: L.secondWords)
    let f := run junk reorderPackedBits ω ⟨0, s, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let b := L.blockWidth
  have hm : L.moved.length = L.positions.length := List.length_map _
  have hshift : ∀ i < 2 * L.pairs, b + L.shift i ≤ L.bitOffset :=
    fun i hi => (Nat.add_le_add_left (h.shifts_fit i hi) _).trans h.packed_fit
  have hp : L.packed x < 2 ^ L.bitOffset := sparsePack_bound L.shift h.disjoint hshift
  have hmove (p : ℕ) (hp : p ∈ L.positions) :
      p % b + L.shift (p / b) ≤ L.bitOffset := by
    have hb : p % b < b := Nat.mod_lt p h.block_pos
    exact (Nat.add_le_add_right hb.le _).trans (hshift (p / b) (h.support p hp).1)
  have hpm : ∀ j ∈ L.moved, j ≤ L.bitOffset := by
    intro j hj
    obtain ⟨p, hi, rfl⟩ := List.mem_map.mp hj
    exact hmove p hi
  let vals := L.moved.length
  let expected := m.putWords 0 [L.packed x, pack L.flagsWidth (L.moved.map fun p => 2 ^ (L.bitOffset - p)),
    L.bitOffset, ones L.flagsWidth vals, collector L.flagsWidth vals,
    L.flagsWidth * (vals - 1), 2 ^ vals - 1]
  let v := run junk reorderPackedBits ω ⟨0, expected, .running⟩ 7
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w (FusionTrie.project L.moved (L.packed x).testBit)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    reorderPackedBits_correct junk ω m L.flagsWidth L.bitOffset (L.packed x) L.moved
      h.offset_lt h.scatter_fit hp h.flags_fit (by simpa only [hm] using h.width_fit)
      (by simpa only [hm] using h.count_fit) hpm
  have ht : FusionTrie.project L.moved (L.packed x).testBit =
      FusionTrie.project L.positions x.testBit := by
    simp only [FusionTrie.project, ProjectionLayout.moved, List.map_map, Function.comp_def]
    apply congrArg (pack 1)
    apply List.map_congr_left
    intro p hp
    have hx := h.support p hp
    rw [show (L.packed x).testBit (p % b + L.shift (p / b)) = x.testBit p from
      sparsePack_testBit b (2 * L.pairs) L.mask x p L.shift h.block_pos hx.1 hx.2 h.disjoint]
  have hstart : expected = s := by
    dsimp only [expected, vals, s, ProjectionLayout.secondWords]
    rw [hm]
  have hrun : v = f := congrArg
    (fun mem => run junk reorderPackedBits ω ⟨0, mem, .running⟩ 7) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) ht), hout.2.2⟩

end FusionFields
end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {x : ℕ}
    (h : ProjectionReady a L x) (hreg : ∀ r, 10 ≤ r → b.regs r = a.regs r) :
    ProjectionReady b L x := by
  constructor
  · intro i hi
    rw [hreg _ (Nat.le_add_right ..)]
    exact h.first i hi
  · intro i hi
    rw [hreg _ (by omega)]
    exact h.second i hi
  · rw [hreg _ (by decide), h.mask]
  · rw [hreg _ (by decide), h.input]
  · rw [hreg _ (by decide)]
    exact h.ret

set_option maxHeartbeats 500000 in
private theorem loadFirstProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadFirstProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 0 ((x &&& L.mask) :: L.firstWords), .halted⟩ := by
  have h0 := h.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.first 4 (by simp [ProjectionLayout.firstWords])
  simp [ProjectionLayout.firstWords] at h0 h1 h2 h3 h4
  simp [loadFirstProjection, run, Function.iterate_succ_apply', step, h.mask, h.input,
    h0, h1, h2, h3, h4, ProjectionLayout.firstWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval, BitVec.ofNat_and]

set_option maxHeartbeats 500000 in
private theorem loadSecondProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadSecondProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 1 L.secondWords, .halted⟩ := by
  have h0 := h.second 0 (by simp [ProjectionLayout.secondWords])
  have h1 := h.second 1 (by simp [ProjectionLayout.secondWords])
  have h2 := h.second 2 (by simp [ProjectionLayout.secondWords])
  have h3 := h.second 3 (by simp [ProjectionLayout.secondWords])
  have h4 := h.second 4 (by simp [ProjectionLayout.secondWords])
  have h5 := h.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5
  simp [loadSecondProjection, run, Function.iterate_succ_apply', step,
    h0, h1, h2, h3, h4, h5, ProjectionLayout.secondWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval]

-- The linked code itself can be reused as a standalone subroutine.
theorem projectKey_checks : ClosedFragment projectKey ∧ PrivateRegister projectKey 31 :=
  checkLinkedFragment_sound (by decide)

theorem projectKey_low : writesBelow projectKey 10 = true := by decide

theorem projectKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (hV : L.Valid w)
    (h : ProjectionReady m L x) :
    let out := run junk projectKey ω ⟨0, m, .running⟩ 34
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  let a := run junk loadFirstProjection ω ⟨0, m, .running⟩ 7
  let b := run junk packMaskedBlocks ω ⟨0, a.mem, .running⟩ 12
  let c := run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7
  let d := run junk reorderPackedBits ω ⟨0, c.mem, .running⟩ 7
  have ha := loadFirstProjection_correct junk ω m L x h
  have ha' : a.mem = m.putWords 0 ((x &&& L.mask) :: L.firstWords) := congrArg Config.mem ha
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    simpa only [b, ha'] using hV.first_correct junk ω m x
  have hpa : ProjectionReady a.mem L x := h.copy
    (run_preserves_high junk ω (show writesBelow loadFirstProjection 10 = true by decide) _ 7)
  have hpb : ProjectionReady b.mem L x := hpa.copy
    (run_preserves_high junk ω (show writesBelow packMaskedBlocks 10 = true by decide) _ 12)
  have hc := loadSecondProjection_correct junk ω b.mem L x hpb
  have hc' : c.mem = b.mem.putWords 0 (L.packed x :: L.secondWords) := by
    change (run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7).mem = _
    rw [hc]
    change b.mem.putWords 1 L.secondWords = (b.mem.setReg 0 (.word (BitVec.ofNat w (L.packed x)))).putWords 1 L.secondWords
    rw [← hb.2.1, Mem.setReg_self_value]
  have hpc : ProjectionReady c.mem L x := hpb.copy
    (run_preserves_high junk ω (show writesBelow loadSecondProjection 10 = true by decide) _ 7)
  have hd : d.status = .halted ∧
      d.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      d.mem.heap = b.mem.heap ∧ d.mem.next = b.mem.next ∧ d.mem.coin = b.mem.coin := by
    simpa only [d, hc'] using hV.second_correct junk ω b.mem x
  have haH : a.status = .halted := congrArg Config.status ha
  have hcH : c.status = .halted := congrArg Config.status hc
  have checksA : ClosedFragment loadFirstProjection ∧ PrivateRegister loadFirstProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksB : ClosedFragment packMaskedBlocks ∧ PrivateRegister packMaskedBlocks 30 :=
    checkLinkedFragment_sound (by decide)
  have checksC : ClosedFragment loadSecondProjection ∧ PrivateRegister loadSecondProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksD : ClosedFragment reorderPackedBits ∧ PrivateRegister reorderPackedBits 30 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 30 projectionStages 33 m d.mem :=
    .cons (by decide) checksA.1 checksA.2 h.ret haH <|
    .cons (by decide) checksB.1 checksB.2 hpa.ret hb.1 <|
    .cons (by decide) checksC.1 checksC.2 hpb.ret hcH <|
    .cons (by decide) checksD.1 checksD.2 hpc.ret hd.1 (.nil _)
  have hf : run junk projectKey ω ⟨0, m, .running⟩ 34 =
      ⟨(linkSequence 30 0 projectionStages).length, d.mem, .halted⟩ := tr.halt junk ω 30
  dsimp only
  rw [hf]
  exact ⟨rfl, hd.2.1, hd.2.2.1.trans hb.2.2.1, hd.2.2.2.1.trans hb.2.2.2.1,
    hd.2.2.2.2.trans hb.2.2.2.2⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem KeyBlock.copy {w : ℕ} {a b : Mem w} {addr : ℕ} {keys : List ℕ}
    (h : KeyBlock a addr keys) (he : b.heap = a.heap) : KeyBlock b addr keys := by
  constructor
  · rw [he]
    exact h.contents
  · exact h.word_fit

set_option maxHeartbeats 600000 in
theorem confirmRow_missing {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (hzero : m.regs 0 = .word 0) :
    let f := run junk confirmRow ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word 0 ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  simp [run, Function.iterate_succ_apply', confirmRow, step, hzero, Mem.setReg,
    Function.update, BinOp.eval]

set_option maxHeartbeats 850000 in
theorem confirmRow_from_match {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (keys : List ℕ) (x i : ℕ) (hi : i < keys.length) (hw : keys.length ≤ w)
    (hx : x < 2 ^ w)
    (hmatch : FusionTrie.Matches keys.toFinset x keys[i])
    (hkeys : KeyBlock m addr keys) (hptr : m.regs 29 = .ptr addr)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x))
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) :
    let f := run junk confirmRow ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  let W := BitVec.ofNat w
  obtain ⟨block, hheap, hsize, hdata⟩ := hkeys.contents
  have hload : i < block.size := hi.trans_le hsize
  have hdata' := hdata i hi
  have hiw : i + 1 < 2 ^ w := (Nat.succ_le_of_lt (hi.trans_le hw)).trans_lt Nat.lt_two_pow_self
  have hip : i < 2 ^ w := (Nat.lt_succ_self i).trans hiw
  have hpos : 0 < w := (Nat.zero_le i).trans_lt (hi.trans_le hw)
  have hone : 1 < 2 ^ w := Nat.one_lt_two_pow hpos.ne'
  have hword : W (i + 1) ≠ 0 := by
    intro he
    have h := congrArg BitVec.toNat he
    change (BitVec.ofNat w (i + 1)).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiw] at h
    exact Nat.succ_ne_zero _ h
  have hsub : W (i + 1) - (1#w) = W i := by
    change BitVec.ofNat w (i + 1) - BitVec.ofNat w 1 = BitVec.ofNat w i
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hone (Nat.succ_pos _), Nat.succ_sub_one]
  have hidx : (W i).toNat = i := by simp [W, Nat.mod_eq_of_lt hip]
  have hkey : keys[i] < 2 ^ w := hkeys.word_fit _ (List.getElem_mem hi)
  have heq : W keys[i] = W x ↔ keys[i] = x := by
    constructor
    · intro he
      have he' := congrArg BitVec.toNat he
      simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey, Nat.mod_eq_of_lt hx] using he'
    · exact congrArg W
  have hrowNonzero : m.regs 0 ≠ .word 0 := by
    rw [hrow]
    exact fun he => hword (Val.word.inj he)
  have hstart : run junk confirmRow ω ⟨0, m, .running⟩ 1 = ⟨3, m, .running⟩ := by
    simp [run, step, confirmRow]
    exact hrowNonzero
  let read := ((m.setReg 1 (.word 1)).setReg 2 (.word (W i))).setReg 3 (.word (W keys[i]))
  let packed := read.setReg 4 (.word (if keys[i] = x then 1 else 0))
  have hread : run junk confirmRow ω ⟨3, m, .running⟩ 4 = ⟨7, packed, .running⟩ := by
    dsimp only [W] at hsub hidx heq
    simp [run, Function.iterate_succ_apply', confirmRow, step, hrow, hsub, hidx, hptr, hquery,
      hheap, hload, hdata', heq, packed, read, W, Mem.setReg, Function.update, BinOp.eval,
      -BitVec.toNat_ofNat, -BitVec.toNat_sub]
  have hrun : f = run junk confirmRow ω ⟨7, packed, .running⟩ 4 := by
    change run junk confirmRow ω ⟨0, m, .running⟩ 9 = _
    rw [show 9 = 1 + (4 + 4) by decide, run_add_steps, hstart, run_add_steps, hread]
  have hone' : (1 : BitVec w) ≠ 0 := by
    intro he
    have h := congrArg BitVec.toNat he
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hone] at h
    exact Nat.one_ne_zero h
  rw [hrun]
  by_cases he : keys[i] = x
  · have hs : run junk confirmRow ω ⟨7, packed, .running⟩ 4 = ⟨10, packed, .halted⟩ := by
      simp [run, Function.iterate_succ_apply', confirmRow, step, packed, he,
        hpos.ne', Mem.setReg, Function.update]
    rw [hs]
    exact ⟨rfl, Or.inr ⟨i, hi, he, by simp [packed, read, Mem.setReg, Function.update, W, hrow]⟩,
      rfl, rfl, rfl⟩
  · have hm : x ∉ keys := by
      intro hm
      have hself : FusionTrie.Matches keys.toFinset x x := ⟨List.mem_toFinset.mpr hm, by simp⟩
      exact he (FusionTrie.matches_unique hmatch hself)
    have hs : run junk confirmRow ω ⟨7, packed, .running⟩ 4 =
        ⟨9, packed.setReg 0 (.word 0), .halted⟩ := by
      simp [run, Function.iterate_succ_apply', confirmRow, step, packed, he, Mem.setReg, Function.update]
    rw [hs]
    exact ⟨rfl, Or.inl ⟨hm, by simp [Mem.setReg, Function.update]⟩, rfl, rfl, rfl⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

set_option maxHeartbeats 500000 in
private theorem loadMatchRows_words {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (xs : List ℕ) (hlen : xs.length = 5) (h : WordBundle m 21 xs) :
    run junk loadMatchRows ω ⟨0, m, .running⟩ 6 = ⟨5, m.putWords 1 xs, .halted⟩ := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    simp at hlen
  subst rest
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  simp at h0 h1 h2 h3 h4
  simp [loadMatchRows, run, Function.iterate_succ_apply', step, h0, h1, h2, h3, h4,
    Mem.putWords, Mem.setReg, Function.update]

/-- A zero result applies to the empty table. Otherwise the row has
the unique key matching the query in the compressed trie. -/
def MatchAnswer {w : ℕ} (keys : List ℕ) (x : ℕ) (out : Val w) : Prop :=
  (keys = [] ∧ out = .word 0) ∨
    ∃ (i : ℕ) (hi : i < keys.length), out = .word (BitVec.ofNat w (i + 1)) ∧
      FusionTrie.Matches keys.toFinset x keys[i]

set_option maxHeartbeats 850000 in
open Classical in
private theorem matchWords_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (keys columns : List ℕ) (x : ℕ)
    (hcols : FusionTrie.Covers keys.toFinset columns)
    (hwidth : columns.length + 1 ≤ w) (hfit : (columns.length + 1) * keys.length ≤ w) :
    let s := m.putWords 0 (FusionTrie.project columns x.testBit :: matchWords keys columns)
    let f := run junk matchRows ω ⟨0, s, .running⟩ 15
    f.status = .halted ∧ MatchAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  by_cases hne : keys = []
  · let r := columns.length + 1
    let q := FusionTrie.project columns x.testBit
    have hq : q < 2 ^ (r - 1) := by
      simpa [r, q] using FusionTrie.project_bound columns x.testBit
    have h := matchRows_correct junk ω m r q [] [] (Nat.succ_pos _) hwidth
      (by simp) rfl hq (by simp) (by simp)
    change (run junk matchRows ω ⟨0,
      m.putWords 0 (q :: matchWords [] columns), .running⟩ 15).status = .halted ∧
       (run junk matchRows ω ⟨0,
      m.putWords 0 (q :: matchWords [] columns), .running⟩ 15).mem.heap = m.heap ∧
       _ at h
    let y := run junk matchRows ω ⟨0, m.putWords 0 (q :: matchWords [] columns), .running⟩ 15
    have hy : f = y := by simp only [f, s, hne, y, q]
    have hk : ∃ k ≤ 0, y.mem.regs 0 = .word (BitVec.ofNat w k) := by
      obtain ⟨k, hk, ha, _, _⟩ := h.2.2.2.2
      exact ⟨k, hk, ha⟩
    obtain ⟨k, hk, he⟩ := hk
    have hzero : y.mem.regs 0 = .word 0 := by
      change y.mem.regs 0 = .word (BitVec.ofNat w 0)
      rw [Nat.eq_zero_of_le_zero hk] at he
      exact he
    rw [hy]
    exact ⟨h.1, Or.inl ⟨hne, hzero⟩, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · have h := FusionTrie.match_projected_keys junk ω m keys columns x hne hcols hwidth hfit
    exact ⟨h.1, Or.inr h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩

set_option maxHeartbeats 1300000 in
theorem match_trace_words {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (x : ℕ) (xs : List ℕ)
    (hlen : xs.length = 5)
    (hV : L.Valid w) (hproject : ProjectionReady m L x)
    (hrows : WordBundle m 21 xs) (hret : m.regs 31 ≠ .word 0)
    (hmatch : ∀ (a : Mem w),
      let s := a.putWords 0 (FusionTrie.project L.positions x.testBit :: xs)
      let f := run junk matchRows ω ⟨0, s, .running⟩ 15
      f.status = .halted ∧ MatchAnswer keys x (f.mem.regs 0) ∧
        f.mem.heap = a.heap ∧ f.mem.next = a.next ∧ f.mem.coin = a.coin) :
    ∃ out,
      FragmentSequenceTrace junk ω 31 matchStages 55 m out ∧ MatchAnswer keys x (out.regs 0) ∧
      (∀ r, 10 ≤ r → out.regs r = m.regs r) ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin := by
  let a := run junk projectKey ω ⟨0, m, .running⟩ 34
  let b := run junk loadMatchRows ω ⟨0, a.mem, .running⟩ 6
  let c := run junk matchRows ω ⟨0, b.mem, .running⟩ 15
  have ha := projectKey_correct junk ω m L x hV hproject
  have haHi := run_preserves_high junk ω projectKey_low ⟨0, m, .running⟩ 34
  have hbRows : WordBundle a.mem 21 xs := by
    intro i hi
    rw [haHi _ (by omega)]
    exact hrows i hi
  have hb := loadMatchRows_words junk ω a.mem xs hlen hbRows
  have hbMem : b.mem = a.mem.putWords 0 (FusionTrie.project L.positions x.testBit :: xs) := by
    change (run junk loadMatchRows ω ⟨0, a.mem, .running⟩ 6).mem = _
    rw [hb]
    change a.mem.putWords 1 xs =
      (a.mem.setReg 0 (.word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)))).putWords 1
        xs
    rw [← ha.2.1, Mem.setReg_self_value]
  have hbHi := run_preserves_high junk ω
    (show writesBelow loadMatchRows 10 = true by decide) ⟨0, a.mem, .running⟩ 6
  have hc : c.status = .halted ∧ MatchAnswer keys x (c.mem.regs 0) ∧
      c.mem.heap = a.mem.heap ∧ c.mem.next = a.mem.next ∧ c.mem.coin = a.mem.coin := by
    simpa only [c, hbMem] using hmatch a.mem
  have hcHi := run_preserves_high junk ω
    (show writesBelow matchRows 10 = true by decide) ⟨0, b.mem, .running⟩ 15
  have hhi (r : ℕ) (hr : 10 ≤ r) : c.mem.regs r = m.regs r :=
    (hcHi r hr).trans ((hbHi r hr).trans (haHi r hr))
  have haRet : a.mem.regs 31 ≠ .word 0 := by rw [haHi _ (by decide)]; exact hret
  have hbRet : b.mem.regs 31 ≠ .word 0 := by rw [hbHi _ (by decide), haHi _ (by decide)]; exact hret
  have bCheck : ClosedFragment loadMatchRows ∧ PrivateRegister loadMatchRows 31 :=
    checkLinkedFragment_sound (by decide)
  have cCheck : ClosedFragment matchRows ∧ PrivateRegister matchRows 31 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 31 matchStages 55 m c.mem :=
    .cons (by decide) projectKey_checks.1 projectKey_checks.2 hret ha.1 <|
    .cons (by decide) bCheck.1 bCheck.2 haRet (congrArg Config.status hb) <|
    .cons (by decide) cCheck.1 cCheck.2 hbRet hc.1 (.nil _)
  exact ⟨c.mem, tr, hc.2.1, hhi, hc.2.2.1.trans ha.2.2.1,
    hc.2.2.2.1.trans ha.2.2.2.1, hc.2.2.2.2.trans ha.2.2.2.2⟩

theorem match_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (x : ℕ)
    (hV : L.Valid w) (hproject : ProjectionReady m L x)
    (hrows : WordBundle m 21 (matchWords keys L.positions)) (hret : m.regs 31 ≠ .word 0)
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length + 1 ≤ w)
    (hrowFit : (L.positions.length + 1) * keys.length ≤ w) :
    ∃ out,
      FragmentSequenceTrace junk ω 31 matchStages 55 m out ∧ MatchAnswer keys x (out.regs 0) ∧
      (∀ r, 10 ≤ r → out.regs r = m.regs r) ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin :=
  match_trace_words junk ω m L keys x _ (by simp [matchWords]) hV hproject hrows hret
    (fun a => matchWords_correct junk ω a keys L.positions x hcols hrowWidth hrowFit)

set_option maxHeartbeats 1600000 in
theorem lookupNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (addr x : ℕ)
    (hV : L.Valid w) (hready : LookupReady m L keys addr x) (hx : x < 2 ^ w)
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length + 1 ≤ w)
    (hrowFit : (L.positions.length + 1) * keys.length ≤ w) :
    let f := run junk lookupNode ω ⟨0, m, .running⟩ 65
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  obtain ⟨c, tr, hc, hhi, hheap, hnext, hcoin⟩ := match_trace junk ω m L keys x hV
    hready.project hready.rows hready.outerReturn hcols hrowWidth hrowFit
  let d := run junk confirmRow ω ⟨0, c, .running⟩ 9
  have hcKey : KeyBlock c addr keys :=
    hready.keyBlock.copy hheap
  have hcPtr : c.regs 29 = .ptr addr := (hhi 29 (by decide)).trans hready.keyPointer
  have hcInput : c.regs 28 = .word (BitVec.ofNat w x) :=
    (hhi 28 (by decide)).trans hready.project.input
  have hlen : keys.length ≤ w :=
    (Nat.one_mul keys.length).symm.le.trans ((Nat.mul_le_mul_right keys.length
      (Nat.succ_pos L.positions.length)).trans hrowFit)
  have hd : d.status = .halted ∧ LookupAnswer keys x (d.mem.regs 0) ∧
      d.mem.heap = c.heap ∧ d.mem.next = c.next ∧ d.mem.coin = c.coin := by
    rcases hc with ⟨hk, hz⟩ | ⟨i, hi, hm, hmatch⟩
    · have h := confirmRow_missing junk ω c hz
      exact ⟨h.1, Or.inl ⟨by simp [hk], h.2.1⟩, h.2.2⟩
    · exact confirmRow_from_match junk ω c addr keys x i hi hlen hx hmatch hcKey hcPtr hcInput hm
  have hcRet : c.regs 31 ≠ .word 0 := by rw [hhi _ (by decide)]; exact hready.outerReturn
  have dCheck : ClosedFragment confirmRow ∧ PrivateRegister confirmRow 31 :=
    checkLinkedFragment_sound (by decide)
  have hdTr : FragmentSequenceTrace junk ω 31 [confirmRow] 9 c d.mem :=
    .cons (by decide) dCheck.1 dCheck.2 hcRet hd.1 (.nil _)
  have htr : FragmentSequenceTrace junk ω 31 lookupStages 64 m d.mem := tr.append hdTr
  have hf : run junk lookupNode ω ⟨0, m, .running⟩ 65 =
      ⟨(linkSequence 31 0 lookupStages).length, d.mem, .halted⟩  := htr.halt junk ω 31
  dsimp only
  rw [hf]
  exact ⟨rfl, hd.2.1, hd.2.2.1.trans hheap,
    hd.2.2.2.1.trans hnext,
    hd.2.2.2.2.trans hcoin⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- A don't-care position needs no copy of the raw key's bit.
The mutable row can always store zero in such a position. -/
theorem masked_row_match {keys : Finset ℕ} {x key : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hkey : key ∈ keys) :
    rowMatches (project cols x.testBit) (project cols (rowBranch keys key))
      (project cols (rowCare keys key)) ↔ Matches keys x key := by
  classical
  have h := projected_key_match (query := x) hc hkey
  change rowMatches (project cols x.testBit) (project cols key.testBit)
    (project cols (rowCare keys key)) ↔ Matches keys x key at h
  rw [← h, rowMatches_iff, rowMatches_iff]
  have he (j : ℕ) (hj : (project cols (rowCare keys key)).testBit j = true) :
      (project cols (rowBranch keys key)).testBit j = (project cols key.testBit).testBit j := by
    simp only [project_bit] at hj ⊢
    cases r : cols[j]? with
    | none => simp [r] at hj
    | some i =>
      have ht : rowCare keys key i = true := by simpa [r] using hj
      simp [r, rowBranch, ht]
  constructor
  · intro h j hj
    exact (h j hj).trans (he j hj)
  · intro h j hj
    exact (h j hj).trans (he j hj).symm

open Classical in
theorem insert_old_row_bits {keys : Finset ℕ} {query first key i : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let p := branchBit query first
    let mark := decide (i = p ∧ agreeAbove first key p)
    rowCare (insert query keys) key i = (rowCare keys key i || mark) ∧
      rowBranch (insert query keys) key i = (rowBranch keys key i || (mark && first.testBit p)) := by
  intro p mark
  have hc := cares_insert_existing (bit := i) hfirst hq hk
  have hcare : rowCare (insert query keys) key i = (rowCare keys key i || mark) := by
    apply Bool.eq_iff_iff.mpr
    simpa [mark, rowCare, p] using hc
  refine ⟨hcare, ?_⟩
  by_cases he : i = p ∧ agreeAbove first key p
  · have hpos := he.1
    have hmark : mark = true := decide_eq_true he
    have hnew : rowCare (insert query keys) key i = true := by rw [hcare, hmark, Bool.or_true]
    have hne : query ≠ first := fun eq => hq (eq.symm ▸ hfirst.1)
    have hDirection : first.testBit p = key.testBit p := block_direction hfirst hk hne he.2
    have hOld : rowCare keys key i = false := by
      change decide (Cares keys key i) = false
      apply decide_eq_false
      rw [hpos]
      exact old_block_care_clear hfirst hne he.2 hk
    rw [hpos] at hnew hOld
    simp [rowBranch, hmark, hpos, hnew, hOld, hDirection]
  · have hmark : mark = false := decide_eq_false he
    simp [rowBranch, hcare, hmark]

open Classical in
theorem insert_new_row_bits {keys : Finset ℕ} {query first i : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    let p := branchBit query first
    rowCare (insert query keys) query i =
      (decide (i = p) || (decide (p < i) && rowCare keys first i)) ∧
      rowBranch (insert query keys) query i =
        ((decide (i = p) && query.testBit p) || (decide (p < i) && rowBranch keys first i)) := by
  intro p
  have hc : rowCare (insert query keys) query i =
      (decide (i = p) || (decide (p < i) && rowCare keys first i)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [rowCare, p] using cares_insert_new (bit := i) hfirst hq
  refine ⟨hc, ?_⟩
  by_cases he : i = p
  · rw [he] at hc
    simp [rowBranch, hc, he]
  · by_cases he' : p < i
    · have hdir : query.testBit i = first.testBit i := agree_above_branch _ _ _ he'
      simp [rowBranch, hc, he, he', hdir]
    · simp [rowBranch, hc, he, he']

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
/-- With spare zero columns, wildcard matching still returns the full
trie's row. A fixed row width can be retained as columns are inserted. -/
theorem fixedWidthMaskedMatch_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (x r : ℕ) (hne : keys ≠ [])
    (hcols : Covers keys.toFinset columns) (hguard : columns.length < r)
    (hr : r ≤ w) (hfit : r * keys.length ≤ w) :
    let W := BitVec.ofNat w
    let q := project columns x.testBit
    let branches := keys.map (fun y => project columns (rowBranch keys.toFinset y))
    let cares := keys.map (fun y => project columns (rowCare keys.toFinset y))
    let start := m.putWords 0 [q, pack r branches, pack r cares, ones r keys.length,
      guards r keys.length, r]
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (W (i + 1)) ∧
        Matches keys.toFinset x keys[i] := by
  intro W q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hpow : 2 ^ columns.length ≤ 2 ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hB : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact (project_bound _ _).trans_le hpow
  have hC : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact (project_bound _ _).trans_le hpow
  have hQ : q < 2 ^ (r - 1) := (project_bound _ _).trans_le hpow
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset x keys[i] := by
    have hr := masked_row_match (x := x) hcols (List.mem_toFinset.mpr (List.getElem_mem hi))
    have hb : bs[i]? = some (project columns (rowBranch keys.toFinset keys[i])) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc : cs[i]? = some (project columns (rowCare keys.toFinset keys[i])) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb, hc]
    constructor
    · rintro ⟨b, c, eb, ec, hm⟩
      exact hr.mp ((Option.some.inj eb).symm ▸ (Option.some.inj ec).symm ▸ hm)
    · exact fun hm => ⟨_, _, rfl, rfl, hr.mpr hm⟩
  have hs := matchRows_correct junk ω m r q bs cs ((Nat.zero_le _).trans_lt hguard)
    hr (by simpa only [hbs] using hfit) (hbs.trans hcs.symm) hQ hB hC
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ keys.length, f.mem.regs 0 = .word (W k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧ (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, Mem.putWords, hbs] using hs
  obtain ⟨hf, hh, hn, hc, k, hk, hout, hmax, hselected⟩ := hspec
  have hp : 0 < keys.length := List.length_pos_iff.mpr hne
  obtain ⟨y, hy⟩ := exists_match keys.toFinset
    ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩ x
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy.1)
  have hmi : Matches keys.toFinset x keys[i] := by simpa only [he] using hy
  have hkp := (Nat.zero_le i).trans_lt (hmax i ((hrow i hi).mpr hmi))
  have hidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hk
  have heq : k - 1 + 1 = k := Nat.sub_add_cancel hkp
  exact ⟨hf, hh, hn, hc, k - 1, hidx, hout.trans (congrArg (fun n => Val.word (W n)) heq.symm),
    (hrow _ hidx).mp (hselected hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

theorem fixedMatchWords_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (keys columns : List ℕ) (x r : ℕ)
    (hcols : Covers keys.toFinset columns) (hwidth : columns.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) :
    let start := m.putWords 0 (project columns x.testBit :: fixedMatchWords keys columns r)
    let out := run junk matchRows ω ⟨0, start, .running⟩ 15
    out.status = .halted ∧ MatchAnswer keys x (out.mem.regs 0) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro start out
  by_cases hne : keys = []
  · subst keys
    let q := project columns x.testBit
    have hq : q < 2 ^ (r - 1) :=
      (project_bound columns x.testBit).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hr : 0 < r := by omega
    have h := matchRows_correct junk ω m r q [] [] hr hrw (by simp) rfl hq (by simp) (by simp)
    obtain ⟨hh, hm, hn, hc, k, hk, ho, _, _⟩ := h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨hh, Or.inl ⟨rfl, ho⟩, hm, hn, hc⟩
  · obtain ⟨hhalt, hheap, hnext, hcoin, hmatch⟩ :=
      fixedWidthMaskedMatch_correct junk ω m keys columns x r hne hcols hwidth hrw hfit
    exact ⟨hhalt, Or.inr hmatch, hheap, hnext, hcoin⟩

theorem fixed_match_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys : List ℕ) (x r : ℕ)
    (hV : L.Valid w) (hproject : ProjectionReady m L x)
    (hrows : WordBundle m 21 (fixedMatchWords keys L.positions r)) (hret : m.regs 31 ≠ .word 0)
    (hcols : Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) :
    ∃ out,
      FragmentSequenceTrace junk ω 31 matchStages 55 m out ∧ MatchAnswer keys x (out.regs 0) ∧
      (∀ j, 10 ≤ j → out.regs j = m.regs j) ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin :=
  match_trace_words junk ω m L keys x _ (by simp [fixedMatchWords]) hV hproject hrows hret
    (fun a => fixedMatchWords_correct junk ω a keys L.positions x r hcols hwidth hrw hfit)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_read_field (r x : ℕ) (a b : List ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    (pack r (a ++ x :: b) >>> (r * a.length)) &&& (2 ^ r - 1) = x := by
  rw [(pack_split r a (x :: b) ha).2, pack, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem pack_zeros_replacement (r n : ℕ) : pack r (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pack, ih, Nat.mul_zero, Nat.zero_add]

private theorem zip_xor_zeros (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero, ih]

/-- The xor of the old field and its replacement changes exactly the
selected field when shifted back into its position. -/
theorem pack_xor_replace (r x y : ℕ) (a b : List ℕ) (hr : 0 < r)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    pack r (a ++ x :: b) ^^^ ((x ^^^ y) <<< (r * a.length)) = pack r (a ++ y :: b) := by
  let tmp := List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0
  have htmp : pack r tmp = (x ^^^ y) <<< (r * a.length) := by
    simp [tmp, pack_append, pack_zeros_replacement, pack, Nat.shiftLeft_eq, Nat.mul_comm]
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have ht : ∀ v ∈ tmp, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rw [(List.mem_replicate.mp hv).2]
      exact Nat.two_pow_pos _
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.xor_lt_two_pow hx hy
      · rw [(List.mem_replicate.mp hv).2]
        exact Nat.two_pow_pos _
  rw [← htmp, pack_xor _ hr _ _ (by simp [tmp]) hxs ht]
  apply congrArg (pack r)
  change (a ++ x :: b).zipWith (· ^^^ ·)
    (List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0) = a ++ y :: b
  rw [List.zipWith_append (by simp), zip_xor_zeros, List.zipWith_cons_cons,
    zip_xor_zeros, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Overwrite one packed field. The input registers contain the word,
the field's bit offset, its width, and its replacement digit. -/
def replacePackedField : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4,
   .bin .shr 6 0 1, .bin .and 6 6 5, .bin .xor 6 6 3,
   .bin .shl 6 6 1, .bin .xor 0 0 6, .halt]

set_option maxHeartbeats 900000 in
theorem replacePackedField_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x y : ℕ) (a b : List ℕ) (hr : 0 < r) (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    let p := r * a.length
    let input := pack r (a ++ x :: b)
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W input))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W y))
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ y :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p input W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hw : 0 < w := by rw [hd] at hfit; omega
  have hw_r : r < 2 ^ w := (show r ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hw_p : p < 2 ^ w := (show p ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have hinput : input < 2 ^ w :=
    (pack_bound r _ hxs).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hmask : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) := word_mask w r hw hw_r
  have hs : W input >>> (W p).toNat = W (input >>> p) := word_shr w input p hinput hw_p
  have hrx : W (input >>> p) &&& W (2 ^ r - 1) = W x := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg W (pack_read_field r x a b ha hx)
  have hxy : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hshift : W (x ^^^ y) <<< (W p).toNat = W ((x ^^^ y) <<< p) := word_shl w _ p hw_p
  have hout : W input ^^^ W ((x ^^^ y) <<< p) = W (pack r (a ++ y :: b)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_xor]
    exact congrArg W (pack_xor_replace r x y a b hr ha hb hx hy)
  dsimp only [W] at hmask hs hrx hxy hshift hout
  simp [f, start, W, run, Function.iterate_succ_apply', replacePackedField, step, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor, -BitVec.ofNat_pow,
    hmask, hs, hrx, hxy, hshift, hout]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem and_shifted_mask (x mask lo : ℕ) :
    x &&& (mask <<< lo) = ((x >>> lo) &&& mask) <<< lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : lo ≤ i
  · have he : lo + (i - lo) = i := Nat.add_sub_of_le hi
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi, he]
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, hi]

theorem pack_band (r : ℕ) (a mid b : List ℕ)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) :
    pack r (a ++ mid ++ b) &&& ((2 ^ (r * mid.length) - 1) <<< (r * a.length)) =
      pack r mid <<< (r * a.length) := by
  rw [and_shifted_mask, List.append_assoc, (pack_split r a (mid ++ b) ha).2,
    (pack_split r mid b hm).1]

private theorem pack_zeroFields (r n : ℕ) : pack r (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pack, ih, Nat.mul_zero, Nat.zero_add]

private theorem zipXor_zero_right (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero, ih]

private theorem zipXor_zero_left (xs : List ℕ) :
    (List.replicate xs.length 0).zipWith (· ^^^ ·) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.zero_xor, ih]

private theorem zipXor_same (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_self, ih]

theorem pack_xor_band (r : ℕ) (a mid b band : List ℕ) (hr : 0 < r)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hlen : mid.length = band.length) (hband : ∀ x ∈ band, x < 2 ^ r) :
    pack r (a ++ mid ++ b) ^^^ (pack r band <<< (r * a.length)) =
      pack r (a ++ (mid.zipWith (· ^^^ ·) band) ++ b) := by
  let pad := List.replicate a.length 0 ++ band ++ List.replicate b.length 0
  have hpack : pack r pad = pack r band <<< (r * a.length) := by
    rw [show pad = List.replicate a.length 0 ++ (band ++ List.replicate b.length 0) by
      simp [pad, List.append_assoc], pack_append, pack_append, List.length_replicate,
      pack_zeroFields, pack_zeroFields, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      Nat.shiftLeft_eq, Nat.mul_comm]
  have hfit : ∀ x ∈ a ++ mid ++ b, x < 2 ^ r := by
    intro x hx
    simp only [List.mem_append] at hx
    exact hx.elim (fun h => h.elim (ha x) (hm x)) (hb x)
  have hpad : ∀ x ∈ pad, x < 2 ^ r := by
    intro x hx
    simp only [pad, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Nat.two_pow_pos _
    · exact hband x hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Nat.two_pow_pos _
  rw [← hpack, pack_xor _ hr _ _ (by simp [pad, hlen]) hfit hpad]
  apply congrArg (pack r)
  change (a ++ mid ++ b).zipWith (· ^^^ ·)
    (List.replicate a.length 0 ++ band ++ List.replicate b.length 0) =
      a ++ (mid.zipWith (· ^^^ ·) band) ++ b
  rw [List.zipWith_append (by simp [hlen]), List.zipWith_append (by simp),
    zipXor_zero_right, zipXor_zero_right]

theorem pack_replace_band (r : ℕ) (a mid b replacement : List ℕ) (hr : 0 < r)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hlen : mid.length = replacement.length) (hnew : ∀ x ∈ replacement, x < 2 ^ r) :
    pack r (a ++ mid ++ b) ^^^ (pack r mid <<< (r * a.length)) ^^^
      (pack r replacement <<< (r * a.length)) = pack r (a ++ replacement ++ b) := by
  rw [pack_xor_band r a mid b mid hr ha hm hb rfl hm, zipXor_same]
  have hz : ∀ x ∈ List.replicate mid.length 0, x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact Nat.two_pow_pos _
  rw [pack_xor_band r a _ b replacement hr ha hz hb (by simp [hlen]) hnew, hlen, zipXor_zero_left]

theorem pack_band_shl (r d lo : ℕ) (xs : List ℕ) :
    (pack r xs <<< lo) <<< d = pack r (xs.map (· <<< d)) <<< lo := by
  simp only [Nat.shiftLeft_eq]
  rw [show xs.map (· * 2 ^ d) = xs.map (2 ^ d * ·) by
    apply List.map_congr_left; intro x _; exact Nat.mul_comm _ _,
    ← pack_mul_map]
  ring

theorem pack_band_shr (r d lo : ℕ) (xs : List ℕ) (hex : ∀ x ∈ xs, 2 ^ d ∣ x) :
    (pack r xs <<< lo) >>> d = pack r (xs.map (· >>> d)) <<< lo := by
  let ys := xs.map (· >>> d)
  have he : ys.map (2 ^ d * ·) = xs := by
    dsimp only [ys]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_def, id_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel' (hex x hx)
  have hp : pack r xs = 2 ^ d * pack r ys := by
    rw [pack_mul_map, he]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp, Nat.mul_assoc,
    Nat.mul_comm (2 ^ d), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def shiftBandDigit (right : Bool) (d x : ℕ) : ℕ :=
  if right then x >>> d else x <<< d

/-- Isolate the selected interval, clear it in the original word, and
put the shifted interval back. Registers zero through three contain
the packed word, start bit, interval width in bits and shift amount. -/
def shiftPackedBand (right : Bool) : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4, .bin .shl 5 5 1,
    .bin .and 6 0 5, .bin .xor 0 0 6, .bin (if right then .shr else .shl) 6 6 3,
    .bin .xor 0 0 6, .halt]

set_option maxHeartbeats 1200000 in
theorem shiftPackedBand_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r d : ℕ) (right : Bool) (a mid b : List ℕ) (hr : 0 < r) (hw : 0 < w) (hd : d < 2 ^ w)
    (hwidth : r * (a ++ mid ++ b).length ≤ w)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hmid : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hnew : ∀ x ∈ mid, shiftBandDigit right d x < 2 ^ r)
    (hdiv : right = true → ∀ x ∈ mid, 2 ^ d ∣ x) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r (a ++ mid ++ b), r * a.length, r * mid.length, d]
    let out := run junk (shiftPackedBand right) ω ⟨0, start, .running⟩ 9
    out.status = .halted ∧ out.mem.regs 0 = .word (W (pack r (a ++ mid.map (shiftBandDigit right d) ++ b))) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W start out
  let lo := r * a.length
  let span := r * mid.length
  let input := pack r (a ++ mid ++ b)
  let mask := (2 ^ span - 1) <<< lo
  let active := pack r mid <<< lo
  let updated := mid.map (shiftBandDigit right d)
  let fresh := pack r updated <<< lo
  have hlen : (a ++ mid ++ b).length = a.length + mid.length + b.length := by simp [Nat.add_assoc]
  have hwlo : lo < 2 ^ w := by
    have h := Nat.mul_le_mul_left r (show a.length ≤ (a ++ mid ++ b).length by rw [hlen]; omega)
    exact (h.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hwspan : span < 2 ^ w := by
    have h := Nat.mul_le_mul_left r (show mid.length ≤ (a ++ mid ++ b).length by rw [hlen]; omega)
    exact (h.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hvalues : ∀ x ∈ a ++ mid ++ b, x < 2 ^ r := by
    intro x hx
    simp only [List.mem_append] at hx
    exact hx.elim (fun h => h.elim (ha x) (hmid x)) (hb x)
  have hin : input < 2 ^ w :=
    (pack_bound r _ hvalues).trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  have hand : input &&& mask = active := pack_band r a mid b ha hmid
  have hac : active < 2 ^ w := by rw [← hand, Nat.and_comm]; exact Nat.and_lt_two_pow _ hin
  have hvalues' : ∀ x ∈ updated, x < 2 ^ r := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hnew v hv
  have hrel : input ^^^ active ^^^ fresh = pack r (a ++ updated ++ b) :=
    pack_replace_band r a mid b updated hr ha hmid hb (by simp [updated]) hvalues'
  have hcm : (1#w <<< (W span).toNat) - 1#w = W (2 ^ span - 1) := word_mask w span hw hwspan
  have hmask : W (2 ^ span - 1) <<< (W lo).toNat = W mask := word_shl w _ _ hwlo
  have hactive : W input &&& W mask = W active := by
    rw [show W input &&& W mask = W (input &&& mask) from BitVec.ofNat_and.symm, hand]
  have hfinal : W input ^^^ W active ^^^ W fresh = W (pack r (a ++ updated ++ b)) := by
    rw [show W input ^^^ W active = W (input ^^^ active) from BitVec.ofNat_xor.symm,
      show W (input ^^^ active) ^^^ W fresh = W (input ^^^ active ^^^ fresh) from BitVec.ofNat_xor.symm, hrel]
  have hop : (if right then BinOp.shr else BinOp.shl).eval (W active) (W d) = W fresh := by
    cases right
    · change W active <<< (W d).toNat = _
      rw [word_shl w _ _ hd]
      exact congrArg W (pack_band_shl r d lo mid)
    · change W active >>> (W d).toNat = _
      rw [word_shr w _ _ hac hd]
      exact congrArg W (pack_band_shr r d lo mid (hdiv rfl))
  have hstate : start = m.putWords 0 [input, lo, span, d] := rfl
  dsimp only [W] at hcm hmask hactive hop hfinal
  dsimp only [out]
  rw [hstate]
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BinOp.eval] at hop <;>
    simp [shiftPackedBand, run, Function.iterate_succ_apply', step, Mem.putWords, Mem.setReg,
      Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, -BitVec.ofNat_xor,
      hcm, hmask, hactive, hop, hfinal, W, List.append_assoc] <;> rfl

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def keepBelow (i x : ℕ) : ℕ := x &&& (2 ^ i - 1)

def keepAtOrAbove (i x : ℕ) : ℕ := x ^^^ keepBelow i x

def insertZeroBit (i x : ℕ) : ℕ := keepBelow i x ^^^ (keepAtOrAbove i x <<< 1)

private theorem pack_repeated (r n v : ℕ) :
    v * ones r n = pack r (List.replicate n v) := by
  unfold ones
  rw [pack_mul_map]
  simp

private theorem zipWith_repeated_and (mask : ℕ) (xs : List ℕ) :
    xs.zipWith (· &&& ·) (List.replicate xs.length mask) = xs.map (· &&& mask) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zipWith_two_maps (g : ℕ → ℕ → ℕ) (a b : ℕ → ℕ) (xs : List ℕ) :
    (xs.map a).zipWith g (xs.map b) = xs.map (fun x => g (a x) (b x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Open a zero column in every row with one mask and a single shift.
Each old row has at least one available high bit. -/
theorem pack_insertZeroBit (r i : ℕ) (xs : List ℕ) (hr : 0 < r) (hi : i < r)
    (hxs : ∀ x ∈ xs, x < 2 ^ (r - 1)) :
    let t := pack r xs
    let low := t &&& ((2 ^ i - 1) * ones r xs.length)
    low ^^^ ((t ^^^ low) <<< 1) = pack r (xs.map (insertZeroBit i)) := by
  intro t low
  let lowRows := xs.map (keepBelow i)
  let highRows := xs.map (keepAtOrAbove i)
  have hpow : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hmask : 2 ^ i - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans (Nat.pow_lt_pow_right (by decide) hi)
  have hlow : low = pack r lowRows := by
    change pack r xs &&& ((2 ^ i - 1) * ones r xs.length) = _
    rw [pack_repeated, pack_and r hr _ _ (by simp) (fun x hx => (hxs x hx).trans_le hpow)]
    · rw [zipWith_repeated_and]
      rfl
    · intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact hmask
  have low_fit (x : ℕ) (hx : x ∈ xs) : keepBelow i x < 2 ^ (r - 1) := by
    unfold keepBelow
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ (hxs x hx)
  have high_fit (x : ℕ) (hx : x ∈ xs) : keepAtOrAbove i x < 2 ^ (r - 1) :=
    Nat.xor_lt_two_pow (hxs x hx) (low_fit x hx)
  have fit0 : ∀ x ∈ lowRows, x < 2 ^ r := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (low_fit y hy).trans_le hpow
  have hhi : t ^^^ low = pack r highRows := by
    rw [hlow]
    change pack r xs ^^^ pack r lowRows = _
    have hl : xs.length = lowRows.length := by simp [lowRows]
    rw [pack_xor r hr xs lowRows hl (fun x hx => (hxs x hx).trans_le hpow) fit0]
    have he := zipWith_two_maps (· ^^^ ·) id (keepBelow i) xs
    rw [List.map_id] at he
    exact congrArg (pack r) he
  have hshift : (pack r highRows) <<< 1 = pack r (highRows.map (· <<< 1)) := by
    simpa only [Nat.shiftLeft_zero] using pack_band_shl r 1 0 highRows
  have fit1 : ∀ x ∈ highRows.map (· <<< 1), x < 2 ^ r := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have h := Nat.mul_lt_mul_of_pos_right (high_fit p hp) (Nat.two_pow_pos 1)
    simpa only [Nat.shiftLeft_eq, ← pow_add, Nat.sub_add_cancel hr] using h
  rw [hhi, hshift, hlow, pack_xor r hr _ _ (by simp [lowRows, highRows]) fit0 fit1, List.map_map]
  exact congrArg (pack r) (zipWith_two_maps _ _ _ _)

def insertPackedZeroColumn : Program :=
  [.const 3 1, .bin .shl 4 3 1, .bin .sub 4 4 3, .bin .mul 4 4 2,
   .bin .and 5 0 4, .bin .xor 0 0 5, .bin .shl 0 0 3, .bin .xor 0 5 0, .halt]

set_option maxHeartbeats 1400000 in
theorem insertPackedZeroColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r i : ℕ) (xs : List ℕ) (hr : 0 < r) (hi : i < r) (hw : r ≤ w)
    (hxs : ∀ x ∈ xs, x < 2 ^ (r - 1)) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r xs, i, ones r xs.length]
    let out := run junk insertPackedZeroColumn ω ⟨0, start, .running⟩ 9
    out.status = .halted ∧ out.mem.regs 0 = .word (W (pack r (xs.map (insertZeroBit i)))) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W start out
  let t := pack r xs
  let mask := (2 ^ i - 1) * ones r xs.length
  let low := t &&& mask
  have hiw : i < 2 ^ w := (hi.trans_le hw).trans Nat.lt_two_pow_self
  have hwpos : 0 < w := hr.trans_le hw
  have hmask : (1#w <<< (W i).toNat) - 1#w = W (2 ^ i - 1) := word_mask w i hwpos hiw
  have hrepeat : W (2 ^ i - 1) * W (ones r xs.length) = W mask := BitVec.ofNat_mul_ofNat _ _
  have hand : W t &&& W mask = W low := BitVec.ofNat_and.symm
  have hhigh : W t ^^^ W low = W (t ^^^ low) := BitVec.ofNat_xor.symm
  have hshift : W (t ^^^ low) <<< (1 : ℕ) = W ((t ^^^ low) <<< 1) := by
    have h : 1 < 2 ^ w := Nat.one_lt_two_pow hwpos.ne'
    have he := word_shl w (t ^^^ low) 1 h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] using he
  have hfinal : W low ^^^ W ((t ^^^ low) <<< 1) = W (pack r (xs.map (insertZeroBit i))) := by
    dsimp only [W]
    rw [← BitVec.ofNat_xor]
    exact congrArg (BitVec.ofNat w) (pack_insertZeroBit r i xs hr hi hxs)
  dsimp only [W, t] at hmask hrepeat hand hhigh hshift hfinal
  have h1 : (1#w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hwpos.ne')]
  simp [out, start, W, run, Function.iterate_succ_apply', step, insertPackedZeroColumn, Mem.putWords,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor,
    -BitVec.ofNat_pow, hmask, hrepeat, hand, hhigh, h1, hshift, hfinal]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem keepBelow_bit (x col i : ℕ) :
    (keepBelow col x).testBit i = (x.testBit i && decide (i < col)) := by
  simp [keepBelow, Bool.and_comm]

private theorem keepAtOrAbove_bit (x col i : ℕ) :
    (keepAtOrAbove col x).testBit i = (x.testBit i && decide (col ≤ i)) := by
  unfold keepAtOrAbove
  rw [Nat.testBit_xor, keepBelow_bit]
  by_cases he : i < col
  · have hx : ¬ col ≤ i := by omega
    simp [he, hx]
  · have hx : col ≤ i := by omega
    simp [he, hx]

theorem insertZeroBit_testBit (x col i : ℕ) :
    (insertZeroBit col x).testBit i =
      if i < col then x.testBit i else if i = col then false else x.testBit (i - 1) := by
  rw [insertZeroBit, Nat.testBit_xor, keepBelow_bit, Nat.testBit_shiftLeft, keepAtOrAbove_bit]
  by_cases hi : i < col
  · have hn : ¬ col ≤ i - 1 := by omega
    simp [hi, hn]
  · by_cases he : i = col
    · subst i
      by_cases hz : col = 0
      · subst col
        simp
      · have hn : ¬ col ≤ col - 1 := by omega
        simp [hn]
    · have hle : col ≤ i - 1 := by omega
      have hone : 1 ≤ i := by omega
      simp [hi, he, hle, hone]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- Opening a zero column agrees with transporting the old projection
to a list with one new, previously unset coordinate. -/
theorem project_insert_zero (lo hi : List ℕ) (p : ℕ) (bit : ℕ → Bool) (hp : bit p = false) :
    insertZeroBit lo.length (project (lo ++ hi) bit) = project (lo ++ p :: hi) bit := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [insertZeroBit_testBit]
  by_cases hl : i < lo.length
  · simp [hl, project_bit, List.getElem?_append_left hl]
  · have hl' : lo.length ≤ i := Nat.le_of_not_gt hl
    by_cases he : i = lo.length
    · simp [he, project_bit, List.getElem?_append_right hl', hp]
    · have hi' : lo.length ≤ i - 1 := by omega
      have hs : i - lo.length = i - 1 - lo.length + 1 := by omega
      simp [hl, he, project_bit, List.getElem?_append_right hl', List.getElem?_append_right hi',
        hs, List.getElem?_cons_succ]

/-- For a newly added significant position the old rows all had
don't-care at that coordinate. Opening the same column in their
care and branch matrices inserts zeros for both. -/
theorem open_significant_column {keys : Finset ℕ} {key p : ℕ} {lo hi : List ℕ}
    (hc : Covers keys (lo ++ hi)) (hk : key ∈ keys) (hp : p ∉ lo ++ hi) :
    insertZeroBit lo.length (project (lo ++ hi) (rowCare keys key)) =
        project (lo ++ p :: hi) (rowCare keys key) ∧
      insertZeroBit lo.length (project (lo ++ hi) (rowBranch keys key)) =
        project (lo ++ p :: hi) (rowBranch keys key) := by
  classical
  have hzero : rowCare keys key p = false := by
    unfold rowCare
    exact decide_eq_false (fun h => hp (hc key hk p h))
  exact ⟨project_insert_zero lo hi p _ hzero, project_insert_zero lo hi p _ (by simp [rowBranch, hzero])⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_xor (columns : List ℕ) (f g : ℕ → Bool) :
    project columns (fun i => f i ^^ g i) =
      project columns f ^^^ project columns g := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, project_bit]
  cases columns[j]? <;> simp

theorem project_mark (cols : List ℕ) (p col : ℕ)
    (hcol : ∀ i, cols[i]? = some p ↔ i = col) (value : Bool) :
    project cols (fun i => decide (i = p) && value) = if value then 2 ^ col else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [project_bit]
  cases value
  · cases cols[i]? <;> simp
  · rcases h : cols[i]? with _ | q
    · have hne : i ≠ col := by intro he; have e := (hcol i).mpr he; rw [h] at e; contradiction
      simp [Ne.symm hne]
    · have he : q = p ↔ i = col := by simpa only [h, Option.some.injEq] using hcol i
      change (decide (q = p) && true) = (2 ^ col).testBit i
      simp [he, Nat.testBit_two_pow, eq_comm (a := col)]

open Classical in
private theorem old_row_bits_xor {keys : Finset ℕ} {query first key q : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (hk : key ∈ keys) :
    let p := branchBit query first
    let mark := decide (q = p ∧ agreeAbove first key p)
    rowCare (insert query keys) key q = (rowCare keys key q ^^ mark) ∧
      rowBranch (insert query keys) key q =
        (rowBranch keys key q ^^ (mark && first.testBit p)) := by
  classical
  intro p mark
  have he := insert_old_row_bits (i := q) ha hx hk
  change rowCare (insert query keys) key q = (rowCare keys key q || mark) ∧
    rowBranch (insert query keys) key q = (rowBranch keys key q || (mark && first.testBit p)) at he
  obtain ⟨hc, hb⟩ := he
  by_cases hq : q = p ∧ agreeAbove first key p
  · have hm : mark = true := decide_eq_true hq
    have hne : query ≠ first := fun h => hx (h.symm ▸ ha.1)
    have old : rowCare keys key q = false := by
      unfold rowCare
      apply decide_eq_false
      rw [hq.1]
      exact old_block_care_clear ha hne hq.2 hk
    rw [hc, hb]
    simp [hm, rowBranch, old]
  · have hm : mark = false := decide_eq_false hq
    simp [hm, hc, hb]

open Classical in
/-- Old rows are patched by one column mask after opening a missing
column. The mask changes only rows sharing the matched prefix. -/
theorem patch_projected_old_row {keys : Finset ℕ} {query first key : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (hk : key ∈ keys)
    (cols : List ℕ) (col : ℕ)
    (hcol : ∀ i, cols[i]? = some (branchBit query first) ↔ i = col) :
    let p := branchBit query first
    let mark := if agreeAbove first key p then 2 ^ col else 0
    project cols (rowCare (insert query keys) key) =
        project cols (rowCare keys key) ^^^ mark ∧
      project cols (rowBranch (insert query keys) key) =
        project cols (rowBranch keys key) ^^^ (if first.testBit p then mark else 0) := by
  intro p mark
  let test := fun q => decide (q = p) && decide (agreeAbove first key p)
  let cmp := fun q => decide (q = p) && (decide (agreeAbove first key p) && first.testBit p)
  have hc (q : ℕ) :
      rowCare (insert query keys) key q = (rowCare keys key q ^^ test q) := by
    have he := (old_row_bits_xor (q := q) ha hx hk).1
    by_cases hq : q = p <;> by_cases hh : agreeAbove first key p <;>
      simpa [test, hq, hh, p] using he
  have hb (q : ℕ) :
      rowBranch (insert query keys) key q = (rowBranch keys key q ^^ cmp q) := by
    have he := (old_row_bits_xor (q := q) ha hx hk).2
    by_cases hq : q = p <;> by_cases hh : agreeAbove first key p <;>
      simpa [cmp, hq, hh, p] using he
  have htest : project cols test = mark := by
    have h := project_mark cols p col hcol (decide (agreeAbove first key p))
    simpa only [mark, test, decide_eq_true_eq] using h
  have hcmp : project cols cmp = if first.testBit p then mark else 0 := by
    have h := project_mark cols p col hcol (decide (agreeAbove first key p) && first.testBit p)
    by_cases he : agreeAbove first key p <;> cases hbit : first.testBit p <;> simpa [cmp, he, mark, hbit] using h
  refine ⟨?_, ?_⟩
  · rw [show rowCare (insert query keys) key = fun q => rowCare keys key q ^^ test q from funext hc,
      project_xor, htest]
  · rw [show rowBranch (insert query keys) key = fun q => rowBranch keys key q ^^ cmp q from funext hb,
      project_xor, hcmp]

private theorem pack_xor_map {α : Type*} (r : ℕ) (hr : 0 < r)
    (xs : List α) (left right : α → ℕ)
    (hl : ∀ x ∈ xs, left x < 2 ^ r) (hh : ∀ x ∈ xs, right x < 2 ^ r) :
    pack r (xs.map (fun x => left x ^^^ right x)) =
      pack r (xs.map left) ^^^ pack r (xs.map right) := by
  rw [pack_xor r hr _ _ (by simp)]
  · congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq, true_and]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
        (fun y hy => hh y (List.mem_cons_of_mem x hy))
  · simpa using hl
  · simpa using hh

open Classical in
/-- One packed column XOR gives every existing row its new trie care bit.
The branch matrix changes by that same word when the old group takes branch one. -/
theorem patch_packed_old_rows {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col : ℕ)
    (hk : ∀ k ∈ rows, k ∈ keys) (hwidth : columns.length ≤ r) (hcr : col < r)
    (hcol : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col) :
    let p := branchBit query first
    let mark := pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0))
    pack r (rows.map (fun k => project columns (rowCare (insert query keys) k))) =
        pack r (rows.map (fun k => project columns (rowCare keys k))) ^^^ mark ∧
      pack r (rows.map (fun k => project columns (rowBranch (insert query keys) k))) =
        pack r (rows.map (fun k => project columns (rowBranch keys k))) ^^^
          (if first.testBit p then mark else 0) := by
  intro p mark
  have hr : 0 < r := by omega
  let flag := fun k => if agreeAbove first k p then 2 ^ col else 0
  have hf (x : ℕ) (_ : x ∈ rows) : flag x < 2 ^ r := by
    unfold flag
    split
    · exact Nat.pow_lt_pow_right (by decide) hcr
    · exact Nat.two_pow_pos r
  have project_fit (f : ℕ → Bool) : project columns f < 2 ^ r :=
    (project_bound columns f).trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  constructor
  · rw [← pack_xor_map r hr rows (fun k => project columns (rowCare keys k)) flag
      (fun k _ => project_fit _) hf]
    congr 1
    exact List.map_congr_left (fun k hmem =>
      (patch_projected_old_row ha hx (hk k hmem) columns col hcol).1)
  · cases hbit : first.testBit p with
    | false =>
      simp [hbit]
      congr 1
      apply List.map_congr_left
      intro k hmem
      simpa [hbit, p] using (patch_projected_old_row ha hx (hk k hmem) columns col hcol).2
    | true =>
      simp only [hbit, if_true]
      rw [← pack_xor_map r hr rows (fun k => project columns (rowBranch keys k)) flag
        (fun k _ => project_fit _) hf]
      congr 1
      apply List.map_congr_left
      intro k hmem
      simpa [hbit, flag, p] using (patch_projected_old_row ha hx (hk k hmem) columns col hcol).2

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

/-- Replace every cared-for bit at or below the pivot by a wildcard.
The remaining masked tests match exactly the selected prefix block. -/
theorem prefix_row_match {keys : Finset ℕ} {first key p : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project cols first.testBit) (project cols (rowBranch keys key))
        (project cols (fun i => decide (p < i) && rowCare keys key i)) ↔
      agreeAbove first key p := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro matched i hi care
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hc key hk i care)
    have hbit := matched j
    simp only [project_bit, hj, Option.map_some, Option.getD_some] at hbit
    have hcare : rowCare keys key i = true := decide_eq_true care
    simpa [hi, hcare, rowBranch] using hbit
  · intro matchPrefix j hj
    simp only [project_bit] at hj ⊢
    rcases h : cols[j]? with _ | i
    · simp [h] at hj
    · simp only [h, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      simpa [h, rowBranch, hj.2] using matchPrefix i hj.1 (of_decide_eq_true hj.2)

/-- In sorted column order, the raw prefix filter is one contiguous
mask on the projected row. -/
theorem project_above_pivot {cols : List ℕ} (p col : ℕ) (f : ℕ → Bool)
    (hord : ∀ j i, cols[j]? = some i → (p < i ↔ col < j)) :
    project cols (fun i => decide (p < i) && f i) =
      keepAtOrAbove (col + 1) (project cols f) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [keepAtOrAbove, Nat.testBit_xor, keepBelow, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, project_bit]
  rcases h : cols[j]? with _ | i
  · simp
  · simp only [Option.map_some, Option.getD_some, hord j i h]
    by_cases hj : col < j
    · simp [hj, show ¬ j < col + 1 by omega]
    · simp [hj, show j < col + 1 by omega]

/-- The selected raw position and its index determine the same strict
upper range in a sorted array of distinct significant positions. -/
theorem above_pivot_iff_index {cols : List ℕ} {p col : ℕ}
    (hs : cols.Pairwise (· < ·)) (hp : cols[col]? = some p)
    {j i : ℕ} (hj : cols[j]? = some i) :
    p < i ↔ col < j := by
  obtain ⟨hcol, hpos⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hrow, hraw⟩ := List.getElem?_eq_some_iff.mp hj
  have hs' := List.pairwise_iff_getElem.mp hs
  constructor
  · intro h
    by_contra! hle
    rcases Nat.lt_or_eq_of_le hle with hlt | he
    · have hreverse := hs' j col hrow hcol hlt
      rw [hraw, hpos] at hreverse
      omega
    · subst j
      have he := Option.some.inj (hp.symm.trans hj)
      omega
  · intro h
    rw [← hpos, ← hraw]
    exact hs' col j hcol hrow h

private theorem zipWith_mapped_rows {α β γ δ : Type*} (op : β → γ → δ)
    (f : α → β) (g : α → γ) (rows : List α) :
    (rows.map f).zipWith op (rows.map g) = rows.map (fun k => op (f k) (g k)) := by
  induction rows with
  | nil => rfl
  | cons k rows ih => simp [ih]

/-- One parallel wildcard match produces the guard bits for the whole
prefix block. Shifting the result down turns it into the update mask. -/
theorem prefix_update_mask {keys : Finset ℕ} {first p : ℕ}
    (rows columns : List ℕ) (r col : ℕ) (hc : Covers keys columns)
    (hf : first ∈ keys) (hk : ∀ k ∈ rows, k ∈ keys) (hr : 0 < r)
    (hwidth : columns.length < r) (hcol : col < r)
    (hord : ∀ j i, columns[j]? = some i → (p < i ↔ col < j)) :
    let q := project columns first.testBit
    let b := rows.map (fun k => project columns (rowBranch keys k))
    let c := rows.map (fun k => keepAtOrAbove (col + 1) (project columns (rowCare keys k)))
    let rep := ones r rows.length
    let g := guards r rows.length
    let dif := ((q * rep) ^^^ pack r b) &&& pack r c
    let mask := (((dif + g) - rep) ^^^ g) &&& g
    mask >>> (r - 1 - col) =
      pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0)) := by
  intro q b c rep g dif mask
  have hfit (f : ℕ → Bool) : project columns f < 2 ^ (r - 1) :=
    (project_bound columns f).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbs : ∀ x ∈ b, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hfit _
  have hcs : ∀ x ∈ c, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [← project_above_pivot p col _ hord]
    exact hfit _
  have stepMatch := match_mask r q b c hr (by simp [b, c]) (hfit _) hbs hcs
  dsimp only at stepMatch
  have hmask :
      mask = pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0)) := by
    have he : b.zipWith (fun x y => if rowMatches q x y then 2 ^ (r - 1) else 0) c =
        rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0) := by
      dsimp only [b, c]
      rw [zipWith_mapped_rows]
      apply List.map_congr_left
      intro k hmem
      rw [← project_above_pivot p col _ hord]
      simp [q, prefix_row_match hc hf (hk k hmem)]
    rw [he] at stepMatch
    simpa [mask, dif, g, rep, b] using stepMatch
  rw [hmask]
  have hd : ∀ x ∈ rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0),
      2 ^ (r - 1 - col) ∣ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    split
    · exact pow_dvd_pow _ (by omega)
    · exact dvd_zero _
  have hshift := pack_band_shr r (r - 1 - col) 0 _ hd
  simp only [Nat.shiftLeft_zero, List.map_map] at hshift
  rw [hshift]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_apply]
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
    congr 1
    omega
  · simp

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

theorem unique_pivot_index {columns : List ℕ} {p col : ℕ}
    (hs : columns.Pairwise (· < ·)) (hp : columns[col]? = some p) :
    ∀ j, columns[j]? = some p ↔ j = col := by
  intro j
  constructor
  · intro hj
    have h₁ := above_pivot_iff_index hs hp hj
    have h₂ := above_pivot_iff_index hs hj hp
    omega
  · rintro rfl
    exact hp

private theorem new_row_care_xor {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (i : ℕ) :
    let p := branchBit query first
    rowCare (insert query keys) query i =
      (decide (i = p) ^^ (decide (p < i) && rowCare keys first i)) := by
  intro p
  have h := (insert_new_row_bits (i := i) ha hx).1
  by_cases hi : i = p
  · subst i
    simpa [p] using h
  · simpa [p, hi] using h

private theorem new_row_branch_xor {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (i : ℕ) :
    let p := branchBit query first
    rowBranch (insert query keys) query i =
      ((decide (i = p) && query.testBit p) ^^ (decide (p < i) && rowBranch keys first i)) := by
  intro p
  have h := (insert_new_row_bits (i := i) ha hx).2
  by_cases hi : i = p
  · subst i
    simpa [p] using h
  · simpa [p, hi] using h

/-- The new row is the matched row above the pivot, plus its own direction
at the pivot. Every column below the pivot remains a wildcard. -/
theorem project_new_row {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (columns : List ℕ) (col : ℕ)
    (hcol : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col)
    (hs : columns.Pairwise (· < ·)) :
    let p := branchBit query first
    project columns (rowCare (insert query keys) query) =
        2 ^ col ^^^ keepAtOrAbove (col + 1) (project columns (rowCare keys first)) ∧
      project columns (rowBranch (insert query keys) query) =
        (if query.testBit p then 2 ^ col else 0) ^^^
          keepAtOrAbove (col + 1) (project columns (rowBranch keys first)) := by
  intro p
  have horder j i (h : columns[j]? = some i) : p < i ↔ col < j :=
    above_pivot_iff_index hs ((hcol col).mpr rfl) h
  have haCare : project columns (fun i => decide (i = p)) = 2 ^ col := by
    simpa using (project_mark columns p col hcol true)
  have haBranch := project_mark columns p col hcol (query.testBit p)
  have hcare := funext (new_row_care_xor ha hx)
  have hbranch := funext (new_row_branch_xor ha hx)
  constructor
  · rw [hcare, project_xor, haCare, project_above_pivot p col _ horder]
  · rw [hbranch, project_xor, haBranch, project_above_pivot p col _ horder]

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_get_field (r : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hx : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> (r * i)) &&& (2 ^ r - 1) = xs[i] := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : j < r
  · simp only [hj, decide_true, Bool.and_true]
    rw [pack_testBit r xs hx i j hj, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hpow := (hx _ (List.getElem_mem hi)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [Nat.testBit_lt_two_pow hpow]
    simp [hj]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

set_option maxHeartbeats 2000000 in
theorem constructInsertedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col i : ℕ) (hi : i < rows.length) (hfirst : rows[i] = first)
    (hcol : columns[col]? = some (branchBit query first)) (hsort : columns.Pairwise (· < ·))
    (hwidth : columns.length < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w) :
    let W := BitVec.ofNat w
    let b := rows.map (fun x => project columns (rowBranch keys x))
    let c := rows.map (fun x => project columns (rowCare keys x))
    let dir := if query.testBit (branchBit query first) then 1 else 0
    let start := m.putWords 0 [pack r c, pack r b, r * i, r, col, dir]
    let out := run junk constructInsertedRow ω ⟨0, start, .running⟩ 18
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (project columns (rowCare (insert query keys) query))) ∧
      out.mem.regs 1 = .word (W (project columns (rowBranch (insert query keys) query))) := by
  intro W b c dir start out
  let s := r * i
  let cb := project columns (rowCare keys first)
  let bb := project columns (rowBranch keys first)
  let dm := 2 ^ (col + 1) - 1
  have hcp : col < columns.length := (List.getElem?_eq_some_iff.mp hcol).1
  have hw : 0 < w := by omega
  have hr : r < 2 ^ w := hrw.trans_lt Nat.lt_two_pow_self
  have hp : col < 2 ^ w := (show col ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hs : s < 2 ^ w := (show s ≤ w from
    (Nat.mul_le_mul_left r hi.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hrow (f : ℕ → Bool) : project columns f < 2 ^ r :=
    (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have fits (f : ℕ → ℕ → Bool) : ∀ x ∈ rows.map (fun k => project columns (f k)), x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hrow _
  have total (f : ℕ → ℕ → Bool) : pack r (rows.map (fun k => project columns (f k))) < 2 ^ w :=
    (pack_bound _ _ (fits f)).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hfit))
  have hrowmask : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) :=
    word_mask w r hw hr
  have getC : (W (pack r c) >>> (W s).toNat) &&& W (2 ^ r - 1) = W cb := by
    rw [word_shr w (pack r c) s (total _) hs, ← BitVec.ofNat_and]
    exact congrArg W (by
      have he := pack_get_field r c i (by simpa [c] using hi) (fits _)
      simpa [c, cb, s, hfirst] using he)
  have getB : (W (pack r b) >>> (W s).toNat) &&& W (2 ^ r - 1) = W bb := by
    rw [word_shr w (pack r b) s (total _) hs, ← BitVec.ofNat_and]
    exact congrArg W (by
      have he := pack_get_field r b i (by simpa [b] using hi) (fits _)
      simpa [b, bb, s, hfirst] using he)
  have hpiv : 1#w <<< (W col).toNat = W (2 ^ col) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 col hp
  have hbelow : (W (2 ^ col) <<< (1#w).toNat) - 1#w = W dm := by
    have hfit1 := Nat.one_lt_two_pow hw.ne'
    rw [show (1#w) = W 1 from rfl, word_shl w _ 1 hfit1]
    dsimp only [W, dm]
    rw [Nat.shiftLeft_eq, ← Nat.pow_succ, BitVec.ofNat_sub_ofNat_of_le _ _ hfit1 (Nat.two_pow_pos _)]
  have hhigh (x : ℕ) : W x ^^^ (W x &&& W dm) = W (keepAtOrAbove (col + 1) x) := by
    dsimp only [W, dm, keepAtOrAbove, keepBelow]
    rw [← BitVec.ofNat_and, ← BitVec.ofNat_xor]
  have hdir : W (2 ^ col) * W dir = W (if query.testBit (branchBit query first) then 2 ^ col else 0) := by
    unfold dir
    split <;> simp [W]
  obtain ⟨hcnew, hbnew⟩ := project_new_row ha hx columns col (unique_pivot_index hsort hcol) hsort
  dsimp only [W, s] at hrowmask getC getB hpiv hbelow hhigh hdir
  simp [out, start, W, run, Function.iterate_succ_apply', step, constructInsertedRow,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor,
    -BitVec.ofNat_pow]
  rw [hrowmask, getC, getB, hpiv, hbelow, hhigh, hhigh, hdir, ← BitVec.ofNat_xor,
    ← BitVec.ofNat_xor, hcnew, hbnew]
  exact ⟨rfl, rfl⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem blockSizes_congr {w : ℕ} {a b : Mem w} (h : a.heap = b.heap) :
    blockSizes a = blockSizes b := by
  unfold blockSizes
  rw [h]


theorem SlottedKeyBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (he : n.heap = m.heap) :
    SlottedKeyBlock n addr slots keys := ⟨by rw [he]; exact h.contents, h.distinct, h.wordFit⟩

theorem SlottedKeyBlock.length_eq {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) : slots.length = keys.length := by
  obtain ⟨_, _, _, hl⟩ := h.contents
  exact hl.length_eq

theorem readSlottedKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys)
    (hiReg : m.regs 0 = .word (BitVec.ofNat w i))
    (hslots : m.regs 1 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w s)) (hptr : m.regs 3 = .ptr addr) :
    let out := run junk readSlottedKey ω ⟨0, m, .running⟩ 8
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w keys[i]) := by
  intro out
  let W := BitVec.ofNat w
  obtain ⟨block, hheap, _, hmap⟩ := h.contents
  have hil : i < slots.length := hmap.length_eq.symm ▸ hi
  obtain ⟨hsize, hread⟩ := hmap.get hil hi
  change slots[i] < block.size at hsize
  change block.data slots[i] = .word (W keys[i]) at hread
  have hprod : s ≤ s * slots.length := by simpa using Nat.mul_le_mul_left s (show 1 ≤ slots.length by omega)
  have hsw : s ≤ w := hprod.trans hfit
  have hpos : 0 < w := hs.trans_le hsw
  have hsword : s < 2 ^ w := hsw.trans_lt Nat.lt_two_pow_self
  have hbitpos : s * i < 2 ^ w :=
    ((Nat.mul_le_mul_left _ hil.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hpacked : pack s slots < 2 ^ w :=
    (pack_bound s slots hslot).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hiFit : slots[i] < 2 ^ w :=
    (hslot _ (List.getElem_mem hil)).trans_le (Nat.pow_le_pow_right (by decide) hsw)
  have hidx : (W slots[i]).toNat = slots[i] := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFit]
  have hmul : W i * W s = W (s * i) := by rw [Nat.mul_comm s i]; exact BitVec.ofNat_mul_ofNat _ _
  have hshr : W (pack s slots) >>> (W (s * i)).toNat = W (pack s slots >>> (s * i)) :=
    word_shr w _ _ hpacked hbitpos
  have hmask : 1#w <<< (W s).toNat - 1#w = W (2 ^ s - 1) := word_mask w s hpos hsword
  have hfield : W (pack s slots >>> (s * i)) &&& W (2 ^ s - 1) = W slots[i] := by
    rw [← BitVec.ofNat_and, pack_get_field s slots i hil hslot]
  dsimp only [W] at hmul hshr hmask hfield hidx hread
  simp [out, run, Function.iterate_succ_apply', readSlottedKey, step, Mem.setReg, Function.update,
    BinOp.eval, hiReg, hslots, hwidth, hptr, hheap, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.toNat_shiftLeft, -BitVec.toNat_sub, hmul, hshr, hmask, hfield, hidx, hsize, hread]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (i p s addr : ℕ) (hw : 0 < w)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) (hptr : m.regs 29 = .ptr addr)
    (hpack : m.regs 33 = .word (BitVec.ofNat w p)) (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) :
    let a := ((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, p, s]
    run junk loadSlotWitness ω ⟨0, m, .running⟩ 7 = ⟨6, a.setReg 3 (.ptr addr), .halted⟩ := by
  have hs : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _), Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, loadSlotWitness, hrow, hptr, hpack, hwidth,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, hs]

attribute [local irreducible] run

theorem readSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys) (hptr : m.regs 29 = .ptr addr)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1)))
    (hpack : m.regs 33 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) (hret : m.regs 31 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk readSlotWitness ω ⟨0, m, .running⟩ 16
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W keys[i]) ∧ out.mem.regs 8 = .word (W (i + 1)) := by
  intro W out
  have hlen : 1 ≤ slots.length := by rw [h.length_eq]; omega
  have hsw : s ≤ w :=
    (show s ≤ s * slots.length by simpa using Nat.mul_le_mul_left s hlen).trans hfit
  have hw : 0 < w := hs.trans_le hsw
  let load := run junk loadSlotWitness ω ⟨0, m, .running⟩ 7
  let a := (((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, pack s slots, s]).setReg 3 (.ptr addr)
  have ha : load = ⟨6, a, .halted⟩ :=
    loadSlotWitness_correct junk ω m i (pack s slots) s addr hw hrow hptr hpack hwidth
  let b := run junk readSlottedKey ω ⟨0, a, .running⟩ 8
  have hc : b.status = .halted ∧ b.mem.heap = a.heap ∧ b.mem.next = a.next ∧ b.mem.coin = a.coin ∧
      b.mem.regs 0 = .word (W keys[i]) := by
    apply readSlottedKey_correct junk ω a addr slots keys s i hi hs hfit hslot
    · exact h.copy (by simp [a, Mem.setReg])
    all_goals simp [a, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hb, hbH, hbN, hbC, hbO⟩ := hc
  have hpr : a.regs 31 ≠ .word 0 := by
    simpa [a, Mem.setReg, Function.update, Mem.putWords] using hret
  have hi8 : b.mem.regs 8 = .word (W (i + 1)) := by
    have he := run_preserves_high junk ω (show writesBelow readSlottedKey 7 = true by decide)
      ⟨0, a, .running⟩ 8 8 (by decide)
    change b.mem.regs 8 = a.regs 8 at he
    rw [he]
    simp [a, W, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hc₁, hp₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment loadSlotWitness 31 = true by decide)
  obtain ⟨hc₂, hp₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlottedKey 31 = true by decide)
  have tail : FragmentSequenceTrace junk ω 31 [readSlottedKey] 8 load.mem b.mem := by
    rw [ha]
    exact .cons (by decide) hc₂ hp₂ hpr hb (.nil _)
  have trace : FragmentSequenceTrace junk ω 31 slotWitnessStages 15 m b.mem :=
    .cons (by decide) hc₁ hp₁ hret (by change load.status = .halted; rw [ha]) tail
  have hOut : out = ⟨(linkSequence 31 0 slotWitnessStages).length, b.mem, .halted⟩ :=
    trace.halt junk ω 31
  rw [hOut]
  exact ⟨rfl, by simpa [a, Mem.setReg] using hbH, by simpa [a, Mem.setReg] using hbN,
    by simpa [a, Mem.setReg] using hbC, hbO, hi8⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The mutable row matrices and rank-order slot list describe the same
keys, and the projection descriptor supplies the current column order. -/
structure SlottedLookupReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (addr r s x : ℕ) : Prop where
  project : ProjectionReady m L x
  rows : WordBundle m 21 (fixedMatchWords keys L.positions r)
  keyPointer : m.regs 29 = .ptr addr
  outerReturn : m.regs 31 ≠ .word 0
  slotWord : m.regs 33 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 34 = .word (BitVec.ofNat w s)
  keyBlock : SlottedKeyBlock m addr slots keys

private theorem checkSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (x y i : ℕ) (hw : 0 < w) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x)) (hkey : m.regs 0 = .word (BitVec.ofNat w y))
    (hindex : m.regs 8 = .word (BitVec.ofNat w (i + 1))) :
    let out := run junk checkSlotWitness ω ⟨0, m, .running⟩ 6
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w (if y = x then i + 1 else 0)) := by
  have he : BitVec.ofNat w y = BitVec.ofNat w x ↔ y = x := by
    constructor
    · intro h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat h
    · exact congrArg (BitVec.ofNat w)
  by_cases hh : y = x <;>
    simp [run, Function.iterate_succ_apply', step, checkSlotWitness, hquery, hkey, hindex, he,
      Mem.setReg, Function.update, hh, hw.ne']

attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
theorem confirmSlottedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys slots : List ℕ) (addr s x : ℕ) (hw : 0 < w) (hn : keys.length ≤ w) (hx : x < 2 ^ w)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (hBlock : SlottedKeyBlock m addr slots keys) (hptr : m.regs 29 = .ptr addr)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x))
    (hpack : m.regs 33 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 34 = .word (BitVec.ofNat w s))
    (hret : m.regs 31 ≠ .word 0) (hmatch : MatchAnswer keys x (m.regs 0)) :
    let f := run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  rcases hmatch with ⟨hempty, hzero⟩ | ⟨i, hi, hrow, hmatch⟩
  · have hstep : run junk confirmSlottedRow ω ⟨0, m, .running⟩ 2 = ⟨1, m, .halted⟩ := by
      simp [run, Function.iterate_succ_apply', step, confirmSlottedRow, hzero]
    have hf : f = ⟨1, m, .halted⟩ := by
      change run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24 = _
      rw [show 24 = 2 + 22 by decide, run_add_steps, hstep, run_stable _ _ _ _
        (show Status.halted ≠ Status.running by decide)]
    rw [hf]
    exact ⟨rfl, Or.inl ⟨by simp [hempty], hzero⟩, rfl, rfl, rfl⟩
  · let a := run junk readSlotWitness ω ⟨0, m, .running⟩ 16
    let y := keys[i]
    obtain ⟨ha, ham, han, hac, hay, hai⟩ :=
      readSlotWitness_correct junk ω m addr slots keys s i hi hs hfit hslot hBlock hptr hrow hpack hwidth hret
    have preserve : ∀ j, 10 ≤ j → a.mem.regs j = m.regs j :=
      fun j hj => run_preserves_high junk ω (show writesBelow readSlotWitness 10 = true by decide)
        ⟨0, m, .running⟩ 16 j hj
    have haq : a.mem.regs 28 = .word (BitVec.ofNat w x) := by rw [preserve _ (by decide), hquery]
    have har : a.mem.regs 31 ≠ .word 0 := by rw [preserve _ (by decide)]; exact hret
    have hy : y < 2 ^ w := hBlock.wordFit _ (List.getElem_mem hi)
    let b := run junk checkSlotWitness ω ⟨0, a.mem, .running⟩ 6
    obtain ⟨hb, hbm, hbn, hbc, hbr⟩ := checkSlotWitness_correct junk ω a.mem x y i hw hx hy haq hay hai
    obtain ⟨s₁, p₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlotWitness 31 = true by decide)
    obtain ⟨s₂, p₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment checkSlotWitness 31 = true by decide)
    have ht : FragmentSequenceTrace junk ω 31 confirmSlotStages 22 m b.mem :=
      .cons (by decide) s₁ p₁ hret ha (.cons (by decide) s₂ p₂ har hb (.nil _))
    let pre : Program := [.bnz 0 2, .halt]
    have htail : run junk confirmSlottedRow ω ⟨2, m, .running⟩ 23 =
        ⟨2 + (linkSequence 31 2 confirmSlotStages).length, b.mem, .halted⟩ :=
      ht.haltAt junk ω 31 pre
    have hnonzero : m.regs 0 ≠ .word 0#w := by
      have hf : i + 1 < 2 ^ w := (Nat.succ_le_of_lt hi).trans_lt (hn.trans_lt Nat.lt_two_pow_self)
      rw [hrow]
      intro h
      have he := congrArg BitVec.toNat (Val.word.inj h)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at he
    have hhead : run junk confirmSlottedRow ω ⟨0, m, .running⟩ 1 = ⟨2, m, .running⟩ := by
      simp [run, step, confirmSlottedRow, hnonzero]
    have hf : f = ⟨2 + (linkSequence 31 2 confirmSlotStages).length, b.mem, .halted⟩ := by
      change run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24 = _
      rw [show 24 = 1 + 23 by decide, run_add_steps, hhead, htail]
    rw [hf]
    refine ⟨rfl, ?_, hbm.trans ham, hbn.trans han, hbc.trans hac⟩
    by_cases he : y = x
    · exact Or.inr ⟨i, hi, he, by simpa [he] using hbr⟩
    · have hnot : x ∉ keys := by
        intro hm
        have hs : FusionTrie.Matches keys.toFinset x x := ⟨List.mem_toFinset.mpr hm, by simp⟩
        exact he (FusionTrie.matches_unique hmatch hs)
      exact Or.inl ⟨hnot, by simpa [he] using hbr⟩

set_option maxHeartbeats 1500000 in
theorem lookupSlottedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (addr r s x : ℕ)
    (hV : L.Valid w) (hready : SlottedLookupReady m L keys slots addr r s x)
    (hx : x < 2 ^ w) (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hwidth : L.positions.length < r) (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let f := run junk lookupSlottedNode ω ⟨0, m, .running⟩ 80
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  obtain ⟨a, haTrace, ha, hpr, hm, hn, hc⟩ :=
    fixed_match_trace junk ω m L keys x r hV hready.project hready.rows hready.outerReturn
      hcols hwidth hrw hfit
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hnfit : keys.length ≤ w :=
    (show keys.length ≤ r * keys.length by simpa using Nat.mul_le_mul_right keys.length hr).trans hfit
  have hret : a.regs 31 ≠ .word 0 := by rw [hpr _ (by decide)]; exact hready.outerReturn
  let b := run junk confirmSlottedRow ω ⟨0, a, .running⟩ 24
  obtain ⟨bh, br, bm, bn, bc⟩ := confirmSlottedRow_correct junk ω a keys slots addr s x hw hnfit hx hs
    hfitS hslot (hready.keyBlock.copy hm)
    ((hpr _ (by decide)).trans hready.keyPointer)
    ((hpr _ (by decide)).trans hready.project.input)
    ((hpr _ (by decide)).trans hready.slotWord)
    ((hpr _ (by decide)).trans hready.slotWidth) hret ha
  obtain ⟨hclosed, hpriv⟩ := checkLinkedFragment_sound
    (show checkLinkedFragment confirmSlottedRow 31 = true by decide)
  have htail : FragmentSequenceTrace junk ω 31 [confirmSlottedRow] 24 a b.mem :=
    .cons (by decide) hclosed hpriv hret bh (.nil _)
  have ht : FragmentSequenceTrace junk ω 31 mutableLookupStages 79 m b.mem := haTrace.append htail
  have hf : f = ⟨(linkSequence 31 0 mutableLookupStages).length, b.mem, .halted⟩ := ht.halt junk ω 31
  rw [hf]
  exact ⟨rfl, br, bm.trans hm, bn.trans hn, bc.trans hc⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

private theorem filter_length_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    (keys.filter fun x => decide (x < keys[i])).length = i := by
  induction keys generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hnone : (tail.filter fun x => decide (x < head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using (Nat.not_lt_of_le (hhead a ha).le)
      simp [hnone]
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hfirst := hhead tail[i] (List.getElem_mem hi')
      have he := ih htail i hi'
      simp [List.getElem_cons_succ, hfirst, he]

/-- A row in strict order has its physical row number as strict rank. -/
theorem strict_rank_at_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    keyRank keys.toFinset keys[i] = i := by
  unfold keyRank
  have hnd : keys.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  let p := fun (a : ℕ) => decide (a < keys[i])
  have he : (keys.filter p).toFinset = keys.toFinset.filter (· < keys[i]) := by
    ext a
    simp [p]
  rw [← he, List.toFinset_card_of_nodup (hnd.filter p)]
  exact filter_length_row keys h i hi

/-- Form the second query by taking the extreme bits below the first
mismatch. An exact hit leaves the query unchanged. -/
def secondRankQuery (x first : ℕ) : ℕ :=
  if first < x then setBelow x (branchBit x first) else clearBelow x (branchBit x first)

/-- Two matches determine the strict rank, including exact hits and
queries between or outside the stored keys. -/
theorem strict_rank_from_two_rows (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (x first i : ℕ) (hi : i < keys.length)
    (ha : Matches keys.toFinset x first)
    (hb : Matches keys.toFinset (secondRankQuery x first) keys[i]) :
    keyRank keys.toFinset x = i + if first < x then 1 else 0 := by
  have hiRank := strict_rank_at_row keys h i hi
  rcases Nat.lt_trichotomy first x with hlt | he | hgt
  · have hb' : Matches keys.toFinset (setBelow x (branchBit x first)) keys[i] := by
      simpa only [secondRankQuery, if_pos hlt] using hb
    rw [if_pos hlt, rank_from_predecessor_match ha hlt hb', hiRank]
  · subst first
    have hq : secondRankQuery x x = x := by simp [secondRankQuery, branchBit, clearBelow]
    rw [hq] at hb
    rw [if_neg (Nat.lt_irrefl x), Nat.add_zero, matches_unique ha hb, hiRank]
  · have hn : ¬ first < x := Nat.not_lt_of_ge hgt.le
    have hb' : Matches keys.toFinset (clearBelow x (branchBit x first)) keys[i] := by
      simpa only [secondRankQuery, if_neg hn] using hb
    rw [if_neg hn, Nat.add_zero, rank_from_successor_match ha hgt hb', hiRank]

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem prepareRankQuery_private (r : ℕ) (hr : 10 ≤ r) (h27 : r ≠ 27) (h28 : r ≠ 28) :
    PrivateRegister prepareRankQuery r := by
  intro ins hi he
  have hm : some r ∈ prepareRankQuery.map Instr.destination := List.mem_map.mpr ⟨ins, hi, he⟩
  simp [prepareRankQuery, Instr.destination] at hm
  omega

theorem secondRankQuery_fit (w x first : ℕ) (hw : 0 < w)
    (hx : x < 2 ^ w) (hf : first < 2 ^ w) :
    FusionTrie.secondRankQuery x first < 2 ^ w := by
  have hxor := Nat.xor_lt_two_pow hx hf
  have hbit : FusionTrie.branchBit x first < w := by
    unfold FusionTrie.branchBit
    by_cases he : x ^^^ first = 0
    · simpa [he] using hw
    · exact (Nat.log2_lt he).mpr hxor
  unfold FusionTrie.secondRankQuery
  by_cases h : first < x
  · rw [if_pos h, FusionTrie.setBelow]
    apply Nat.or_lt_two_pow hx
    exact ((Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hbit.le))
  · rw [if_neg h, FusionTrie.clearBelow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact (Nat.div_mul_le_self _ _).trans_lt hx

set_option maxHeartbeats 1300000 in
theorem prepareRankQuery_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (keys : List ℕ) (x i : ℕ) (hi : i < keys.length) (hsize : keys.length ≤ w)
    (hx : x < 2 ^ w) (hkeys : KeyBlock m addr keys) (hptr : m.regs 29 = .ptr addr)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x)) (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) :
    let f := run junk prepareRankQuery ω ⟨0, m, .running⟩ 11
    f.status = .halted ∧
      f.mem.regs 28 = .word (BitVec.ofNat w (FusionTrie.secondRankQuery x keys[i])) ∧
      f.mem.regs 27 = .word (if keys[i] < x then 1 else 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  let W := BitVec.ofNat w
  let y := keys[i]
  let j := FusionTrie.branchBit x y
  obtain ⟨block, hheap, hlen, hdata⟩ := hkeys.contents
  have hload : i < block.size := hi.trans_le hlen
  have hdata' : block.data i = .word (W y) := hdata i hi
  have hiw : i < 2 ^ w := (hi.trans_le hsize).trans Nat.lt_two_pow_self
  have hw : 0 < w := (Nat.zero_le i).trans_lt (hi.trans_le hsize)
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  have hsub : W (i + 1) - (1#w) = W i := by
    dsimp only [W]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ h1 (Nat.succ_pos _), Nat.succ_sub_one]
  have hidx : (W i).toNat = i := by simp [W, Nat.mod_eq_of_lt hiw]
  have hy : y < 2 ^ w := hkeys.word_fit _ (List.getElem_mem hi)
  have hx1 : (W x).toNat = x := by simp [W, Nat.mod_eq_of_lt hx]
  have hy1 : (W y).toNat = y := by simp [W, Nat.mod_eq_of_lt hy]
  have hxor : x ^^^ y < 2 ^ w := Nat.xor_lt_two_pow hx hy
  have hxorWord : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hxorNat : (W (x ^^^ y)).toNat = x ^^^ y := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxor]
  have hj : j < w := by
    dsimp only [j, FusionTrie.branchBit]
    by_cases he : x ^^^ y = 0
    · simpa [he] using hw
    · exact (Nat.log2_lt he).mpr hxor
  have hjw : j < 2 ^ w := hj.trans Nat.lt_two_pow_self
  let flag : BitVec w := if y < x then 1 else 0
  let memo := ((((m.setReg 1 (.word 1)).setReg 2 (.word (W i))).setReg 3 (.word (W y))).setReg 27
    (.word flag)).setReg 6 (.word (W j))
  have hbefore : run junk prepareRankQuery ω ⟨0, m, .running⟩ 6 = ⟨6, memo, .running⟩ := by
    dsimp only [W] at hidx hsub hxorNat hxorWord hx1 hy1 hdata'
    simp [run, Function.iterate_succ_apply', step, prepareRankQuery, hrow, hsub, hidx, hptr,
      hheap, hload, hdata', hquery, hxorNat, hxorWord, hx1, hy1, memo, flag, j, W,
      FusionTrie.branchBit, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.toNat_sub,
      -BitVec.ofNat_xor]
  have hf : f = run junk prepareRankQuery ω ⟨6, memo, .running⟩ 5 := by
    change run junk prepareRankQuery ω ⟨0, m, .running⟩ 11 = _
    rw [show 11 = 6 + 5 by decide, run_add_steps, hbefore]
  have hsr : W x >>> (W j).toNat = W (x >>> j) := word_shr w x j hx hjw
  have hsl : W (x >>> j) <<< (W j).toNat = W (FusionTrie.clearBelow x j) := word_shl w _ _ hjw
  have hsl1 : W 1 <<< (W j).toNat = W (2 ^ j) := by
    rw [word_shl w 1 j hjw, Nat.shiftLeft_eq, Nat.one_mul]
  have hmask : W (2 ^ j) - (1#w) = W (2 ^ j - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ h1 (Nat.two_pow_pos _)
  have hor : W x ||| W (2 ^ j - 1) = W (FusionTrie.setBelow x j) := BitVec.ofNat_or.symm
  rw [hf]
  by_cases h : y < x
  · have hs : run junk prepareRankQuery ω ⟨6, memo, .running⟩ 5 =
        ⟨13, (((memo.setReg 7 (.word (W (2 ^ j)))).setReg 7 (.word (W (2 ^ j - 1)))).setReg 28
          (.word (W (FusionTrie.setBelow x j)))), .halted⟩ := by
      dsimp only [W] at hsl1 hmask hor
      simp [run, Function.iterate_succ_apply', step, prepareRankQuery, hquery, memo, flag,
        h, hw.ne', W, Mem.setReg, Function.update, BinOp.eval,
        -BitVec.toNat_ofNat, -BitVec.ofNat_pow, hsl1, hmask, hor]
    rw [hs]
    simp [FusionTrie.secondRankQuery, j, flag, memo, h, W, y, Mem.setReg, Function.update]
  · have hs : run junk prepareRankQuery ω ⟨6, memo, .running⟩ 5 =
        ⟨9, ((memo.setReg 28 (.word (W (x >>> j)))).setReg 28 (.word (W (FusionTrie.clearBelow x j)))),
          .halted⟩ := by
      dsimp only [W] at hsr hsl
      simp [run, Function.iterate_succ_apply', step, prepareRankQuery, hquery, memo, flag,
        h, W, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, hsr, hsl]
    rw [hs]
    simp [FusionTrie.secondRankQuery, j, flag, memo, h, W, y, Mem.setReg, Function.update]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem finishRank_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (i delta : ℕ) (hw : 0 < w) (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1)))
    (hdelta : m.regs 27 = .word (BitVec.ofNat w delta)) :
    let f := run junk finishRank ω ⟨0, m, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (i + delta)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have hsub : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _),
      Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, finishRank, hrow, hdelta, hsub,
    Mem.setReg, Function.update, BinOp.eval, BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 1300000 in
theorem rankNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (addr x : ℕ)
    (hV : L.Valid w) (hready : LookupReady m L keys addr x) (hx : x < 2 ^ w)
    (hne : keys ≠ []) (hsorted : keys.Pairwise (· < ·))
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length + 1 ≤ w)
    (hrowFit : (L.positions.length + 1) * keys.length ≤ w) :
    let f := run junk rankNode ω ⟨0, m, .running⟩ 126
    f.status = .halted ∧ f.mem.regs 0 = .word
      (BitVec.ofNat w (FusionTrie.keyRank keys.toFinset x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  obtain ⟨a, haTrace, hm, haHi, haHeap, haNext, haCoin⟩ := match_trace junk ω m L keys x hV
    hready.project hready.rows hready.outerReturn hcols hrowWidth hrowFit
  obtain ⟨i, hi, hiOut, hiMatch⟩ : ∃ (i : ℕ) (hi : i < keys.length),
      a.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧ FusionTrie.Matches keys.toFinset x keys[i] :=
    hm.resolve_left (fun h => hne h.1)
  let y := keys[i]
  let q := FusionTrie.secondRankQuery x y
  let diff := if y < x then 1 else 0
  let b := run junk prepareRankQuery ω ⟨0, a, .running⟩ 11
  have hw : 0 < w := (Nat.succ_pos L.positions.length).trans_le hrowWidth
  have hlen : keys.length ≤ w :=
    (Nat.one_mul keys.length).symm.le.trans ((Nat.mul_le_mul_right keys.length
      (Nat.succ_pos L.positions.length)).trans hrowFit)
  have hkey := hready.keyBlock.copy haHeap
  have hy : y < 2 ^ w := hready.keyBlock.word_fit _ (List.getElem_mem hi)
  have haPtr : a.regs 29 = .ptr addr := (haHi 29 (by decide)).trans hready.keyPointer
  have haQuery : a.regs 28 = .word (BitVec.ofNat w x) :=
    (haHi 28 (by decide)).trans hready.project.input
  have hret : a.regs 31 ≠ .word 0 := by rw [haHi _ (by decide)]; exact hready.outerReturn
  obtain ⟨hbStatus, hbQuery, hbFlag, hbHeap, hbNext, hbCoin⟩ :=
    prepareRankQuery_correct junk ω a addr keys x i hi hlen hx hkey haPtr haQuery hiOut
  have hbPrivate (r : ℕ) (hr : 10 ≤ r) (h27 : r ≠ 27) (h28 : r ≠ 28) :
      b.mem.regs r = m.regs r :=
    (run_private_register junk ω (prepareRankQuery_private r hr h27 h28)
      ⟨0, a, .running⟩ 11).trans (haHi r hr)
  have hbProj : ProjectionReady b.mem L q := by
    constructor
    · intro j hj
      have hj5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [hbPrivate _ (by omega) (by omega) (by omega)]
      exact hready.project.first j hj
    · intro j hj
      have hj6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [hbPrivate _ (by omega) (by omega) (by omega)]
      exact hready.project.second j hj
    · rw [hbPrivate _ (by decide) (by decide) (by decide), hready.project.mask]
    · exact hbQuery
    · rw [hbPrivate _ (by decide) (by decide) (by decide)]
      exact hready.project.ret
  have hbRows : WordBundle b.mem 21 (matchWords keys L.positions) := by
    intro j hj
    have hj5 : j < 5 := by simpa [matchWords] using hj
    rw [hbPrivate _ (by omega) (by omega) (by omega)]
    exact hready.rows j hj
  have hbRet : b.mem.regs 31 ≠ .word 0 := by
    rw [hbPrivate _ (by decide) (by decide) (by decide)]
    exact hready.outerReturn
  obtain ⟨c, hcTrace, hn, hcHi, hcHeap, hcNext, hcCoin⟩ := match_trace junk ω b.mem L keys q hV
    hbProj hbRows hbRet hcols hrowWidth hrowFit
  obtain ⟨j, hj, hjOut, hjMatch⟩ : ∃ (j : ℕ) (hj : j < keys.length),
      c.regs 0 = .word (BitVec.ofNat w (j + 1)) ∧ FusionTrie.Matches keys.toFinset q keys[j] :=
    hn.resolve_left (fun h => hne h.1)
  have hcFlag : c.regs 27 = .word (BitVec.ofNat w diff) := by
    rw [hcHi _ (by decide)]
    have he : (if keys[i] < x then (1 : BitVec w) else 0) = BitVec.ofNat w diff := by
      change (if y < x then (1 : BitVec w) else 0) = _
      unfold diff
      split <;> rfl
    exact hbFlag.trans (congrArg Val.word he)
  have hvalue : FusionTrie.keyRank keys.toFinset x = j + diff :=
    FusionTrie.strict_rank_from_two_rows keys hsorted x y j hj hiMatch hjMatch
  let d := run junk finishRank ω ⟨0, c, .running⟩ 4
  have hd := finishRank_correct junk ω c j diff hw hjOut hcFlag
  have hcRet : c.regs 31 ≠ .word 0 := by rw [hcHi _ (by decide)]; exact hbRet
  have bnzCheck : ClosedFragment prepareRankQuery ∧ PrivateRegister prepareRankQuery 31 :=
    checkLinkedFragment_sound (by decide)
  have lastCheck : ClosedFragment finishRank ∧ PrivateRegister finishRank 31 :=
    checkLinkedFragment_sound (by decide)
  have trPrepare : FragmentSequenceTrace junk ω 31 [prepareRankQuery] 11 a b.mem :=
    .cons (by decide) bnzCheck.1 bnzCheck.2 hret hbStatus (.nil _)
  have trLast : FragmentSequenceTrace junk ω 31 [finishRank] 4 c d.mem :=
    .cons (by decide) lastCheck.1 lastCheck.2 hcRet hd.1 (.nil _)
  have ht : FragmentSequenceTrace junk ω 31 rankStages 125 m d.mem :=
    haTrace.append (trPrepare.append (hcTrace.append trLast))
  have hout : run junk rankNode ω ⟨0, m, .running⟩ 126 =
      ⟨(linkSequence 31 0 rankStages).length, d.mem, .halted⟩ := ht.halt junk ω 31
  dsimp only
  rw [hout]
  exact ⟨rfl, hd.2.1.trans (congrArg (fun z => Val.word (BitVec.ofNat w z)) hvalue.symm),
    hd.2.2.1.trans (hcHeap.trans (hbHeap.trans haHeap)),
    hd.2.2.2.1.trans (hcNext.trans (hbNext.trans haNext)),
    hd.2.2.2.2.trans (hcCoin.trans (hbCoin.trans haCoin))⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem adjustSlotRankQuery_private (r : ℕ) (hr : 10 ≤ r) (h27 : r ≠ 27) (h28 : r ≠ 28) :
    PrivateRegister adjustSlotRankQuery r := by
  intro ins hi he
  have hm : some r ∈ adjustSlotRankQuery.map Instr.destination := List.mem_map.mpr ⟨ins, hi, he⟩
  simp [adjustSlotRankQuery, Instr.destination] at hm
  omega

attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
private theorem adjustSlotRankQuery_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (x y : ℕ) (hw : 0 < w) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x)) (hkey : m.regs 0 = .word (BitVec.ofNat w y)) :
    let f := run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 28 = .word (BitVec.ofNat w (FusionTrie.secondRankQuery x y)) ∧
      f.mem.regs 27 = .word (BitVec.ofNat w (if y < x then 1 else 0)) ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  let W := BitVec.ofNat w
  let j := FusionTrie.branchBit x y
  have hx1 : (W x).toNat = x := by simp [W, Nat.mod_eq_of_lt hx]
  have hy1 : (W y).toNat = y := by simp [W, Nat.mod_eq_of_lt hy]
  have hxor : x ^^^ y < 2 ^ w := Nat.xor_lt_two_pow hx hy
  have hxorWord : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hxorNat : (W (x ^^^ y)).toNat = x ^^^ y := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxor]
  have hj : j < w := by
    dsimp only [j, FusionTrie.branchBit]
    by_cases he : x ^^^ y = 0
    · simpa [he] using hw
    · exact (Nat.log2_lt he).mpr hxor
  have hjw : j < 2 ^ w := hj.trans Nat.lt_two_pow_self
  let flag : BitVec w := if y < x then 1 else 0
  let memo := (((m.setReg 1 (.word 1)).setReg 27 (.word flag))).setReg 6 (.word (W j))
  have hbefore : run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 4 = ⟨4, memo, .running⟩ := by
    dsimp only [W] at hx1 hy1 hxorWord hxorNat
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, hkey, hxorNat,
      hxorWord, hx1, hy1, memo, flag, j, W, FusionTrie.branchBit, Mem.setReg, Function.update,
      BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor]
  have hf : f = run junk adjustSlotRankQuery ω ⟨4, memo, .running⟩ 5 := by
    change run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 9 = _
    rw [show 9 = 4 + 5 by decide, run_add_steps, hbefore]
  have hsr : W x >>> (W j).toNat = W (x >>> j) := word_shr w x j hx hjw
  have hsl : W (x >>> j) <<< (W j).toNat = W (FusionTrie.clearBelow x j) := word_shl w _ _ hjw
  have hmask : (1#w <<< (W j).toNat) - 1#w = W (2 ^ j - 1) := word_mask w j hw hjw
  have hor : W x ||| W (2 ^ j - 1) = W (FusionTrie.setBelow x j) := BitVec.ofNat_or.symm
  rw [hf]
  by_cases h : y < x
  · dsimp only [W] at hmask hor
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, memo, flag,
      h, hw.ne', W, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
      -BitVec.ofNat_pow, hmask, hor, FusionTrie.secondRankQuery, j]
  · dsimp only [W] at hsr hsl
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, memo, flag,
      h, W, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
      hsr, hsl, FusionTrie.secondRankQuery, j]

set_option maxHeartbeats 1600000 in
theorem rankSlottedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (addr r s x : ℕ)
    (hV : L.Valid w) (hready : SlottedLookupReady m L keys slots addr r s x)
    (hx : x < 2 ^ w) (hne : keys ≠ []) (horder : keys.Pairwise (· < ·))
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hwidth : L.positions.length < r) (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let f := run junk rankSlottedNode ω ⟨0, m, .running⟩ 140
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.keyRank keys.toFinset x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  obtain ⟨a, haTrace, ha, haHi, haM, haN, haC⟩ :=
    fixed_match_trace junk ω m L keys x r hV hready.project hready.rows hready.outerReturn
      hcols hwidth hrw hfit
  obtain ⟨i, hi, hiOut, hiMatch⟩ := ha.resolve_left (fun h => hne h.1)
  let y := keys[i]
  let q := FusionTrie.secondRankQuery x y
  let diff := if y < x then 1 else 0
  have hw : 0 < w := (show 0 < r by omega).trans_le hrw
  have hy : y < 2 ^ w := hready.keyBlock.wordFit _ (List.getElem_mem hi)
  have haRet : a.regs 31 ≠ .word 0 := by rw [haHi _ (by decide)]; exact hready.outerReturn
  let b := run junk readSlotWitness ω ⟨0, a, .running⟩ 16
  obtain ⟨hbH, hbM, hbN, hbC, hbY, _⟩ := readSlotWitness_correct junk ω a
    addr slots keys s i hi hs hfitS hslot (hready.keyBlock.copy haM)
    ((haHi _ (by decide)).trans hready.keyPointer) hiOut
    ((haHi _ (by decide)).trans hready.slotWord) ((haHi _ (by decide)).trans hready.slotWidth) haRet
  have hbHi (j : ℕ) (hj : 10 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow readSlotWitness 10 = true by decide)
      ⟨0, a, .running⟩ 16 j hj).trans (haHi j hj)
  have hbRet : b.mem.regs 31 ≠ .word 0 := by rw [hbHi _ (by decide)]; exact hready.outerReturn
  let c := run junk adjustSlotRankQuery ω ⟨0, b.mem, .running⟩ 9
  obtain ⟨hcH, hcQ, hcDir, hcM, hcN, hcC⟩ :=
    adjustSlotRankQuery_correct junk ω b.mem x y hw hx hy
      ((hbHi _ (by decide)).trans hready.project.input) hbY
  have hcHigh (j : ℕ) (hj : 10 ≤ j) (h27 : j ≠ 27) (h28 : j ≠ 28) :
      c.mem.regs j = m.regs j :=
    (run_private_register junk ω (adjustSlotRankQuery_private j hj h27 h28)
      ⟨0, b.mem, .running⟩ 9).trans (hbHi j hj)
  have hcRet : c.mem.regs 31 ≠ .word 0 := by rw [hcHigh _ (by decide) (by decide) (by decide)]; exact hready.outerReturn
  have hcProj : ProjectionReady c.mem L q := by
    constructor
    · intro j hj
      have hj5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [hcHigh _ (by omega) (by omega) (by omega)]
      exact hready.project.first j hj
    · intro j hj
      have hj6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [hcHigh _ (by omega) (by omega) (by omega)]
      exact hready.project.second j hj
    · rw [hcHigh _ (by decide) (by decide) (by decide)]
      exact hready.project.mask
    · exact hcQ
    · rw [hcHigh _ (by decide) (by decide) (by decide)]
      exact hready.project.ret
  have hcRows : WordBundle c.mem 21 (fixedMatchWords keys L.positions r) := by
    intro j hj
    have hj5 : j < 5 := by simpa [fixedMatchWords] using hj
    rw [hcHigh _ (by omega) (by omega) (by omega)]
    exact hready.rows j hj
  obtain ⟨d, hdTrace, hd, hdHi, hdM, hdN, hdC⟩ :=
    fixed_match_trace junk ω c.mem L keys q r hV hcProj hcRows hcRet hcols hwidth hrw hfit
  obtain ⟨j, hj, hjOut, hjMatch⟩ := hd.resolve_left (fun h => hne h.1)
  have hdir : d.regs 27 = .word (BitVec.ofNat w diff) := (hdHi _ (by decide)).trans hcDir
  have hcalc : FusionTrie.keyRank keys.toFinset x = j + diff :=
    FusionTrie.strict_rank_from_two_rows keys horder x y j hj hiMatch hjMatch
  have hdRet : d.regs 31 ≠ .word 0 := by rw [hdHi _ (by decide)]; exact hcRet
  let e := run junk finishRank ω ⟨0, d, .running⟩ 4
  obtain ⟨heH, heOut, heM, heN, heC⟩ := finishRank_correct junk ω d j diff hw hjOut hdir
  obtain ⟨bclosed, bpriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlotWitness 31 = true by decide)
  obtain ⟨cclosed, cpriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment adjustSlotRankQuery 31 = true by decide)
  obtain ⟨eclosed, epriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment finishRank 31 = true by decide)
  have hbTrace : FragmentSequenceTrace junk ω 31 [readSlotWitness, adjustSlotRankQuery] 25 a c.mem :=
    .cons (by decide) bclosed bpriv haRet hbH (.cons (by decide) cclosed cpriv hbRet hcH (.nil _))
  have heTrace : FragmentSequenceTrace junk ω 31 [finishRank] 4 d e.mem :=
    .cons (by decide) eclosed epriv hdRet heH (.nil _)
  have ht : FragmentSequenceTrace junk ω 31 mutableRankStages 139 m e.mem :=
    haTrace.append (hbTrace.append (hdTrace.append heTrace))
  have hf : f = ⟨(linkSequence 31 0 mutableRankStages).length, e.mem, .halted⟩ := ht.halt junk ω 31
  rw [hf]
  refine ⟨rfl, by rw [hcalc]; exact heOut, heM.trans (hdM.trans (hcM.trans (hbM.trans haM))),
    heN.trans (hdN.trans (hcN.trans (hbN.trans haN))), heC.trans (hdC.trans (hcC.trans (hbC.trans haC)))⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def readHeaderCells {w : ℕ} (m : Mem w) (block : Block w) (dst source : ℕ) : ℕ → Mem w
  | 0 => m
  | n + 1 =>
    readHeaderCells ((m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source))
      block (dst + 1) (source + 1) n

theorem readHeaderCells_frame {w : ℕ} (m : Mem w) (block : Block w) (dst source n : ℕ) :
    (readHeaderCells m block dst source n).heap = m.heap ∧
      (readHeaderCells m block dst source n).next = m.next ∧
      (readHeaderCells m block dst source n).coin = m.coin := by
  induction n generalizing m dst source with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ih _ _ _

theorem readHeaderCells_outside {w : ℕ} (m : Mem w) (block : Block w) (dst source n r : ℕ)
    (hr : r ≠ 9) (hout : r < dst ∨ dst + n ≤ r) :
    (readHeaderCells m block dst source n).regs r = m.regs r := by
  induction n generalizing m dst source with
  | zero => rfl
  | succ n ih =>
    have hne : r ≠ dst := by rcases hout <;> omega
    have htail : r < dst + 1 ∨ dst + 1 + n ≤ r := by rcases hout <;> omega
    rw [readHeaderCells, ih _ _ _ htail]
    simp [Mem.setReg, Function.update, hr, hne]

theorem readHeaderCells_value {w : ℕ} (m : Mem w) (block : Block w) (dst source n i : ℕ)
    (hdst : 9 < dst) (hi : i < n) :
    (readHeaderCells m block dst source n).regs (dst + i) = block.data (source + i) := by
  induction n generalizing m dst source i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, readHeaderCells]
      rw [readHeaderCells_outside _ _ _ _ _ _ hdst.ne' (Or.inl (by omega))]
      simp [Mem.setReg, Function.update]
    | succ i =>
      rw [readHeaderCells, show dst + (i + 1) = dst + 1 + i by omega, ih _ _ _ i (by omega) (by omega)]
      rw [show source + 1 + i = source + (i + 1) by omega]

private theorem loadHeaderCell_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hsize : source < block.size) (hword : source < 2 ^ w) :
    run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadHeaderCell, hptr, hheap, hsize,
    Nat.mod_eq_of_lt hword, Mem.setReg, Function.update]

private theorem loadHeaderCell_closed (dst source : ℕ) :
    ClosedFragment (loadHeaderCell dst source) := by
  intro pc hpc
  have h : pc = 0 ∨ pc = 1 ∨ pc = 2 := by
    change pc < 3 at hpc
    omega
  rcases h with rfl | rfl | rfl <;> simp [loadHeaderCell, Instr.inside]

private theorem loadHeaderCell_private (dst source : ℕ) (hr : dst < 32) :
    PrivateRegister (loadHeaderCell dst source) 32 := by
  intro ins hi
  simp only [loadHeaderCell, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp [Instr.destination]
  · simpa only [Instr.destination, ne_eq, Option.some.injEq] using hr.ne
  · decide

theorem loadHeaderCells_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source n : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hret : m.regs 32 ≠ .word 0) (hdst : 9 < dst)
    (hreg : dst + n ≤ 32) (hsize : source + n ≤ block.size) (hword : source + n ≤ 2 ^ w) :
    FragmentSequenceTrace junk ω 32 (loadHeaderCells dst source n) (3 * n) m
      (readHeaderCells m block dst source n) := by
  induction n generalizing m dst source with
  | zero => exact .nil m
  | succ n ih =>
    let p := (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source)
    have hpc : run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
        ⟨2, p, .halted⟩ :=
      loadHeaderCell_correct junk ω m block addr dst source hptr hheap (by omega) (by omega)
    have hp : p.regs 8 = .ptr addr := by
      simp [p, Mem.setReg, Function.update, show 8 ≠ dst by omega, hptr]
    have hr : p.regs 32 ≠ .word 0 := by
      simp [p, Mem.setReg, Function.update, show 32 ≠ dst by omega]
      exact hret
    have htail : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n)
        (3 * n) p (readHeaderCells p block (dst + 1) (source + 1) n) :=
      ih p (dst + 1) (source + 1) hp hheap hr (by omega) (by omega) (by omega) (by omega)
    have htail' : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n) (3 * n)
        (run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3).mem
        (readHeaderCells p block (dst + 1) (source + 1) n) := by
      rw [hpc]
      exact htail
    have h := FragmentSequenceTrace.cons (code := loadHeaderCell dst source) (t := 3)
      (by simp [loadHeaderCell]) (loadHeaderCell_closed _ _)
      (loadHeaderCell_private _ _ (by omega)) hret (congrArg Config.status hpc) htail'
    simpa only [loadHeaderCells, readHeaderCells, Nat.mul_succ, Nat.add_comm 3] using h

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def afterSlottedHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := ((m.setReg 29 (m.regs 27)).setReg 30 (.word 1)).setReg 31 (.word 1)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 33 (head.data 18)
  (b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 34 (head.data 19)

private theorem finishSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hsize : 20 ≤ head.size) (hfit : 20 ≤ 2 ^ w)
    (hheap : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk finishSlottedHeader ω ⟨0, m, .running⟩ 8 =
      ⟨7, afterSlottedHeader m head, .halted⟩ := by
  have h18 : (BitVec.ofNat w 18).toNat = 18 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 18 < 2 ^ w by omega)]
  have h19 : (BitVec.ofNat w 19).toNat = 19 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 19 < 2 ^ w by omega)]
  simp [run, Function.iterate_succ_apply', step, finishSlottedHeader, afterSlottedHeader,
    Mem.setReg, Function.update, hptr, hheap, -BitVec.toNat_ofNat, h18, h19,
    show 18 < head.size by omega, show 19 < head.size by omega]

attribute [local irreducible] run readHeaderCells

set_option maxHeartbeats 1200000 in
theorem loadSlottedNode_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr r s x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x)) :
    ∃ out, FragmentSequenceTrace junk ω 32 loadSlottedNodeStages 62 (m.setReg 32 (.word 1)) out ∧
      SlottedLookupReady out L keys slots keyAddr r s x ∧ out.regs 32 ≠ .word 0 ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin ∧
      (∀ i, i = 8 ∨ 35 ≤ i → out.regs i = m.regs i) := by
  let a := m.setReg 32 (.word 1)
  let b := readHeaderCells a head 10 0 18
  let c := afterSlottedHeader b head
  have h20 : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  have hpos : 0 < w := by omega
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hpos.ne')] at h
    exact Nat.one_ne_zero h
  have aRet : a.regs 32 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using hOne
  have aPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hptr
  have trA : FragmentSequenceTrace junk ω 32 (loadHeaderCells 10 0 18) 54 a b :=
    loadHeaderCells_trace junk ω a head addr 10 0 18 aPtr hnode.header aRet
      (by decide) (by decide) ((show 18 ≤ 20 by decide).trans hnode.headerSize)
      ((show 18 ≤ 20 by decide).trans h20)
  have bValue i (hi : i < 18) : b.regs (10 + i) = head.data i := by
    simpa only [Nat.zero_add, b] using readHeaderCells_value a head 10 0 18 i (by decide) hi
  have bFrame : b.heap = m.heap ∧ b.next = m.next ∧ b.coin = m.coin := readHeaderCells_frame a head 10 0 18
  have bKeep i (hn : i ≠ 9) (hi : i < 10 ∨ 28 ≤ i) : b.regs i = a.regs i :=
    readHeaderCells_outside _ _ _ _ _ _ hn hi
  have bRet : b.regs 32 ≠ .word 0 := by rw [bKeep _ (by decide) (Or.inr (by decide))]; exact aRet
  have bPtr : b.regs 8 = .ptr addr := (bKeep _ (by decide) (Or.inl (by decide))).trans aPtr
  have bHead : b.heap addr = some head := by rw [bFrame.1]; exact hnode.header
  have cLow i (hl : 10 ≤ i) (hh : i ≤ 28) : c.regs i = b.regs i := by
    simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
      show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
      show i ≠ 34 by omega]
  have cFirst : WordBundle c 10 L.firstWords := by
    intro i hi
    have hn : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [cLow _ (by omega) (by omega), bValue _ (by omega), hnode.firstWords i hi]
  have cSecond : WordBundle c 15 L.secondWords := by
    intro i hi
    have hn : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [cLow _ (by omega) (by omega), show 15 + i = 10 + (5 + i) by omega,
      bValue _ (by omega), hnode.secondWords i hi]
  have cRows : WordBundle c 21 (fixedMatchWords keys L.positions r) := by
    intro i hi
    have hn : i < 5 := by simpa [fixedMatchWords] using hi
    rw [cLow _ (by omega) (by omega), show 21 + i = 10 + (11 + i) by omega,
      bValue _ (by omega), hnode.matchingWords i hi]
  have cMask : c.regs 26 = .word (BitVec.ofNat w L.mask) := by
    rw [cLow _ (by decide) (by decide), show 26 = 10 + 16 by decide, bValue _ (by decide), hnode.mask]
  have cInput : c.regs 28 = .word (BitVec.ofNat w x) := by
    rw [cLow _ (by decide) (by decide), bKeep _ (by decide) (Or.inr le_rfl)]
    simpa [a, Mem.setReg, Function.update] using hinput
  have cRet : c.regs 32 ≠ .word 0 := by
    simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using bRet
  have cReady : SlottedLookupReady c L keys slots keyAddr r s x := by
    refine ⟨⟨cFirst, cSecond, cMask, cInput, ?_⟩, cRows, ?_, ?_, ?_, ?_, hnode.keyBlock.copy bFrame.1⟩
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using (bValue 17 (by decide)).trans hnode.pointer
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWord
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWidth
  have cRun : run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8 = ⟨7, c, .halted⟩ :=
    finishSlottedHeader_correct junk ω b head addr hnode.headerSize h20 bHead bPtr
  obtain ⟨closed, priv⟩ := checkLinkedFragment_sound (show checkLinkedFragment finishSlottedHeader 32 = true by decide)
  have hcTrace : FragmentSequenceTrace junk ω 32 [finishSlottedHeader] 8 b c := by
    have htail : FragmentSequenceTrace junk ω 32 [] 0 (run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8).mem c := by
      rw [cRun]
      exact .nil _
    exact .cons (by decide) closed priv bRet (congrArg Config.status cRun) htail
  have cKeep i (hi : i = 8 ∨ 35 ≤ i) : c.regs i = m.regs i := by
    have hcb : c.regs i = b.regs i := by
      simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
        show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
        show i ≠ 34 by omega]
    rw [hcb, bKeep _ (by omega) (by omega)]
    simp [a, Mem.setReg, Function.update, show i ≠ 32 by omega]
  exact ⟨c, trA.append hcTrace, cReady, cRet, bFrame.1, bFrame.2.1, bFrame.2.2, cKeep⟩

/-- Sequence a verified slotted-node query with its heap header reads. -/
theorem querySlottedHeapNode_run {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (tail : Program) (t : ℕ) (c : Mem w)
    (htr : FragmentSequenceTrace junk ω 32 loadSlottedNodeStages 62 (m.setReg 32 (.word 1)) c)
    (hc : checkLinkedFragment tail 32 = true) (hne : 0 < tail.length)
    (hret : c.regs 32 ≠ .word 0) (hh : (run junk tail ω ⟨0, c, .running⟩ t).status = .halted) :
    let out := run junk (querySlottedHeapNode tail) ω ⟨0, m, .running⟩ (1 + (62 + t + 1))
    out.status = .halted ∧ out.mem = (run junk tail ω ⟨0, c, .running⟩ t).mem := by
  intro out
  obtain ⟨hcl, hpr⟩ := checkLinkedFragment_sound hc
  have tr₂ : FragmentSequenceTrace junk ω 32 [tail] t c (run junk tail ω ⟨0, c, .running⟩ t).mem :=
    .cons hne hcl hpr hret hh (.nil _)
  have tr := htr.append tr₂
  have hfirst : run junk (querySlottedHeapNode tail) ω ⟨0, m, .running⟩ 1 =
      ⟨1, m.setReg 32 (.word 1), .running⟩ := by
    simp [run, querySlottedHeapNode, step]
  dsimp only [out]
  rw [run_add_steps, hfirst]
  have hrest := tr.haltAt junk ω 32 [.const 32 1]
  change run junk (querySlottedHeapNode tail) ω ⟨1, m.setReg 32 (.word 1), .running⟩ (62 + t + 1) = _ at hrest
  rw [hrest]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem lookupSlottedHeapNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr r s x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hV : L.Valid w) (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x)) (hx : x < 2 ^ w)
    (hcols : FusionTrie.Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let f := run junk lookupSlottedHeapNode ω ⟨0, m, .running⟩ 144
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  obtain ⟨c, tr, hReady, hret, hm, hn, hcoin, _⟩ := loadSlottedNode_trace junk ω m L keys slots
    addr keyAddr r s x head hword hnode hptr hinput
  obtain ⟨hl, hlO, hlM, hlN, hlC⟩ := lookupSlottedNode_correct junk ω c L keys slots keyAddr r s x
    hV hReady hx hcols hwidth hrw hfit hs hfitS hslot
  have hf : f.status = .halted ∧ f.mem = (run junk lookupSlottedNode ω ⟨0, c, .running⟩ 80).mem :=
    querySlottedHeapNode_run junk ω m lookupSlottedNode 80 c tr (by decide) (by decide) hret hl
  exact ⟨hf.1, hf.2.symm ▸ hlO, hf.2.symm ▸ hlM.trans hm, hf.2.symm ▸ hlN.trans hn,
    hf.2.symm ▸ hlC.trans hcoin⟩

set_option maxRecDepth 4096 in
theorem rankSlottedHeapNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr r s x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hV : L.Valid w) (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x)) (hx : x < 2 ^ w)
    (hne : keys ≠ []) (horder : keys.Pairwise (· < ·))
    (hcols : FusionTrie.Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let f := run junk rankSlottedHeapNode ω ⟨0, m, .running⟩ 204
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.keyRank keys.toFinset x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  obtain ⟨c, tr, hReady, hret, hm, hn, hcoin, _⟩ := loadSlottedNode_trace junk ω m L keys slots
    addr keyAddr r s x head hword hnode hptr hinput
  obtain ⟨hl, hlO, hlM, hlN, hlC⟩ := rankSlottedNode_correct junk ω c L keys slots keyAddr r s x
    hV hReady hx hne horder hcols hwidth hrw hfit hs hfitS hslot
  have hf : f.status = .halted ∧ f.mem = (run junk rankSlottedNode ω ⟨0, c, .running⟩ 140).mem :=
    querySlottedHeapNode_run junk ω m rankSlottedNode 140 c tr (by decide) (by decide) hret hl
  exact ⟨hf.1, hf.2.symm ▸ hlO, hf.2.symm ▸ hlM.trans hm, hf.2.symm ▸ hlN.trans hn,
    hf.2.symm ▸ hlC.trans hcoin⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem SlottedPayloadBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots : List ℕ} {payloads : List (Val w)}
    (h : SlottedPayloadBlock m addr slots payloads) (he : n.heap = m.heap) :
    SlottedPayloadBlock n addr slots payloads :=
  ⟨he.symm ▸ h.contents⟩

/-- The existing slot read accepts any stored value, since only the slot
index participates in arithmetic. -/
theorem readSlottedValue_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots : List ℕ) (s i : ℕ) (hil : i < slots.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (block : Block w) (hheap : m.heap addr = some block) (hsize : slots[i] < block.size)
    (hiReg : m.regs 0 = .word (BitVec.ofNat w i))
    (hslots : m.regs 1 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w s)) (hptr : m.regs 3 = .ptr addr) :
    let out := run junk readSlottedKey ω ⟨0, m, .running⟩ 8
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = block.data slots[i] := by
  intro out
  let W := BitVec.ofNat w
  have hprod : s ≤ s * slots.length := by simpa using Nat.mul_le_mul_left s (show 1 ≤ slots.length by omega)
  have hsw : s ≤ w := hprod.trans hfit
  have hpos : 0 < w := hs.trans_le hsw
  have hsword : s < 2 ^ w := hsw.trans_lt Nat.lt_two_pow_self
  have hbitpos : s * i < 2 ^ w :=
    ((Nat.mul_le_mul_left _ hil.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hpacked : pack s slots < 2 ^ w :=
    (pack_bound s slots hslot).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hiFit : slots[i] < 2 ^ w :=
    (hslot _ (List.getElem_mem hil)).trans_le (Nat.pow_le_pow_right (by decide) hsw)
  have hidx : (W slots[i]).toNat = slots[i] := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFit]
  have hmul : W i * W s = W (s * i) := by rw [Nat.mul_comm s i]; exact BitVec.ofNat_mul_ofNat _ _
  have hshr : W (pack s slots) >>> (W (s * i)).toNat = W (pack s slots >>> (s * i)) :=
    word_shr w _ _ hpacked hbitpos
  have hmask : 1#w <<< (W s).toNat - 1#w = W (2 ^ s - 1) := word_mask w s hpos hsword
  have hfield : W (pack s slots >>> (s * i)) &&& W (2 ^ s - 1) = W slots[i] := by
    rw [← BitVec.ofNat_and, pack_get_field s slots i hil hslot]
  dsimp only [W] at hmul hshr hmask hfield hidx
  simp [out, run, Function.iterate_succ_apply', readSlottedKey, step, Mem.setReg, Function.update,
    BinOp.eval, hiReg, hslots, hwidth, hptr, hheap, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.toNat_shiftLeft, -BitVec.toNat_sub, hmul, hshr, hmask, hfield, hidx, hsize]

attribute [local irreducible] run

theorem readSlottedPayload_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots : List ℕ) (payloads : List (Val w)) (s i : ℕ) (hi : i < payloads.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedPayloadBlock m addr slots payloads)
    (hiReg : m.regs 0 = .word (BitVec.ofNat w i))
    (hslots : m.regs 1 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w s)) (hptr : m.regs 3 = .ptr addr) :
    let out := run junk readSlottedKey ω ⟨0, m, .running⟩ 8
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = payloads[i] := by
  intro out
  obtain ⟨B, hB, _, hmap⟩ := h.contents
  have hIndex : i < slots.length := hmap.length_eq.symm ▸ hi
  obtain ⟨hSize, hRead⟩ := hmap.get hIndex hi
  obtain ⟨hH, hHeap, hNext, hCoin, hOut⟩ :=
    readSlottedValue_correct junk ω m addr slots s i hIndex hs hfit hslot B hB hSize hiReg hslots hwidth hptr
  exact ⟨hH, hHeap, hNext, hCoin, hOut.trans hRead⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

/-- Dispatch itself costs one step and leaves the memory untouched.
The selected closed fragment has its original trace at the new address. -/
theorem run_dispatchFragments {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre zero nonzero post : Program) (flag t : ℕ) (m : Mem w)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length) :
    let code := pre ++ dispatchFragments pre.length flag zero nonzero ++ post
    let out := run junk code ω ⟨pre.length, m, .running⟩ (1 + t)
    let isZero := m.regs flag = .word 0
    let chosen := if isZero then zero else nonzero
    let addr := pre.length + 1 + (if isZero then 0 else zero.length)
    out = offsetConfig addr (run junk chosen ω ⟨0, m, .running⟩ t) := by
  intro code out isZero chosen addr
  let begin := pre.length + 1
  let jump := begin + zero.length
  let branch : Program := [.bnz flag jump]
  let left := zero.map (Instr.relocated begin)
  let right := nonzero.map (Instr.relocated jump)
  have hcode : code = ((pre ++ branch) ++ left) ++ right ++ post := by
    simp [code, dispatchFragments, begin, jump, branch, left, right, List.append_assoc]
  have hInstr : code[pre.length]? = some (.bnz flag jump) := by
    change (pre ++ dispatchFragments pre.length flag zero nonzero ++ post)[pre.length]? = _
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hStep : run junk code ω ⟨pre.length, m, .running⟩ 1 =
      ⟨if isZero then begin else jump, m, .running⟩ := by
    simp [run, step, hInstr, isZero, begin]
    split <;> rfl
  change run junk code ω ⟨pre.length, m, .running⟩ (1 + t) = _
  rw [run_add_steps, hStep]
  have hBegin : (pre ++ branch).length = begin := by simp [begin, branch]
  have hJump : ((pre ++ branch) ++ left).length = jump := by
    rw [List.length_append, hBegin]
    simp [jump, left]
  by_cases he : isZero
  · have ht := run_closed_relocated junk ω (pre ++ branch) zero (right ++ post)
      ⟨0, m, .running⟩ t hz hlenz
    rw [hcode]
    simpa only [hBegin, left, offsetConfig, Nat.add_zero, if_pos he, chosen, addr, begin, List.append_assoc]
      using ht
  · have ht := run_closed_relocated junk ω ((pre ++ branch) ++ left) nonzero post
      ⟨0, m, .running⟩ t hn hlenn
    rw [hJump] at ht
    rw [hcode]
    simpa only [right, offsetConfig, Nat.add_zero, if_neg he, chosen, addr, jump, begin, List.append_assoc]
      using ht

/-- Attach a conditional continuation to a verified prefix. Both
branches may be checked against the actual state returned by the prefix. -/
theorem FragmentSequenceTrace.dispatchHalt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (ret flag : ℕ) {codes : List Program} {T : ℕ} {m mid : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m mid)
    (pre zero nonzero post : Program) (t : ℕ)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length)
    (hHalt : (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status = .halted) :
    let front := pre ++ linkSequence ret pre.length codes
    let code := front ++ dispatchFragments front.length flag zero nonzero ++ post
    let isZero := mid.regs flag = .word 0
    let addr := front.length + 1 + (if isZero then 0 else zero.length)
    run junk code ω ⟨pre.length, m, .running⟩ (T + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
  intro front code isZero addr
  let switched := dispatchFragments front.length flag zero nonzero
  obtain ⟨s, hs, hsRun⟩ := trace.link junk ω ret pre (switched ++ post)
  have hRun : run junk code ω ⟨pre.length, m, .running⟩ s = ⟨front.length, mid, .running⟩ := by
    simpa only [code, front, switched, List.append_assoc, List.length_append] using hsRun
  have hNext : run junk code ω ⟨front.length, mid, .running⟩ (1 + t) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) :=
    run_dispatchFragments junk ω front zero nonzero post flag t mid hz hn hlenz hlenn
  have hAt : run junk code ω ⟨pre.length, m, .running⟩ (s + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
    rw [run_add_steps, hRun]
    exact hNext
  have hStop : (offsetConfig addr (run junk (if isZero then zero else nonzero)
      ω ⟨0, mid, .running⟩ t)).status ≠ .running := by
    change (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status ≠ .running
    rw [hHalt]
    decide
  rw [show T + (1 + t) = (s + (1 + t)) + (T - s) by omega, run_add_steps, hAt,
    run_stable _ _ _ _ hStop]

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

private def preparedPayloadRead {w : ℕ} (m : Mem w) (head : Block w) (i : ℕ) : Mem w :=
  let a := ((m.setReg 4 (.word 1)).setReg 10 (m.regs 0)).setReg 0 (.word (BitVec.ofNat w i))
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 1 (head.data 18)
  ((b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 2 (head.data 19)).setReg 3 (m.regs 89)

private theorem preparePayloadRead_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr i : ℕ) (hw : 5 ≤ w)
    (hheap : m.heap addr = some head) (hsize : 20 ≤ head.size)
    (hptr : m.regs 85 = .ptr addr) (hrank : m.regs 0 = .word (BitVec.ofNat w (i + 1))) :
    run junk preparePayloadRead ω ⟨0, m, .running⟩ 9 =
      ⟨8, preparedPayloadRead m head i, .halted⟩ := by
  have h20 : 20 ≤ 2 ^ w := (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hOff (n : ℕ) (hn : n < 20) : (BitVec.ofNat w n).toNat = n := by
    simp [Nat.mod_eq_of_lt (hn.trans_le h20)]
  have hSub : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    change BitVec.ofNat w (i + 1) - BitVec.ofNat w 1 = BitVec.ofNat w i
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ ((show 1 < 20 by decide).trans_le h20) (Nat.succ_pos _),
      Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, preparePayloadRead, preparedPayloadRead,
    Mem.setReg, Function.update, hheap, hptr, hrank, BinOp.eval, -BitVec.toNat_ofNat,
    hOff 18 (by decide), hOff 19 (by decide), show 18 < head.size by omega, show 19 < head.size by omega]
  rw [hSub]

private theorem returnPayloadRead_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk returnPayloadRead ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 1 (m.regs 0)).setReg 0 (m.regs 10), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, returnPayloadRead, Mem.setReg, Function.update]

private theorem absentPayload_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk absentPayload ω ⟨0, m, .running⟩ 21 =
      ⟨1, m.setReg 1 (.word 0), .halted⟩ := by
  have hs : run junk absentPayload ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 1 (.word 0), .halted⟩ := by
    simp [run, Function.iterate_succ_apply', step, absentPayload]
  rw [show 21 = 2 + 19 by decide, run_add_steps, hs]
  exact run_stable _ _ _ _ (show Status.halted ≠ .running by decide) _

attribute [local irreducible] run

set_option maxHeartbeats 1200000 in
theorem readFoundPayload_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr dataAddr : ℕ) (slots : List ℕ) (payloads : List (Val w))
    (s i : ℕ) (hi : i < payloads.length) (hw : 5 ≤ w) (hs : 0 < s)
    (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (hhead : m.heap addr = some head) (hsize : 20 ≤ head.size)
    (hword : head.data 18 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : head.data 19 = .word (BitVec.ofNat w s))
    (hdata : SlottedPayloadBlock m dataAddr slots payloads)
    (hptr : m.regs 85 = .ptr addr) (hPayPtr : m.regs 89 = .ptr dataAddr)
    (hret : m.regs 100 ≠ .word 0) (hrank : m.regs 0 = .word (BitVec.ofNat w (i + 1))) :
    let out := run junk readFoundPayload ω ⟨0, m, .running⟩ 21
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧ out.mem.regs 1 = payloads[i] := by
  intro out
  let a := preparedPayloadRead m head i
  have ha := preparePayloadRead_state junk ω m head addr i hw hhead hsize hptr hrank
  have aRet : a.regs 100 ≠ .word 0 := by simpa [a, preparedPayloadRead, Mem.setReg, Function.update] using hret
  have aStash : a.regs 10 = .word (BitVec.ofNat w (i + 1)) := by
    simpa [a, preparedPayloadRead, Mem.setReg, Function.update] using hrank
  let b := run junk readSlottedKey ω ⟨0, a, .running⟩ 8
  obtain ⟨bH, bHeap, bNext, bCoin, bRead⟩ :=
    readSlottedPayload_correct junk ω a dataAddr slots payloads s i hi hs hfit hslot (hdata.copy rfl)
      (by simp [a, preparedPayloadRead, Mem.setReg, Function.update])
      (by simpa [a, preparedPayloadRead, Mem.setReg, Function.update] using hword)
      (by simpa [a, preparedPayloadRead, Mem.setReg, Function.update] using hwidth)
      (by simpa [a, preparedPayloadRead, Mem.setReg, Function.update] using hPayPtr)
  have bKeep (r : ℕ) (hr : 7 ≤ r) : b.mem.regs r = a.regs r :=
    run_preserves_high junk ω (show writesBelow readSlottedKey 7 = true by decide) ⟨0, a, .running⟩ 8 r hr
  have bRet : b.mem.regs 100 ≠ .word 0 := by rwa [bKeep 100 (by decide)]
  let c := (b.mem.setReg 1 (b.mem.regs 0)).setReg 0 (b.mem.regs 10)
  have hc := returnPayloadRead_state junk ω b.mem
  have trace : FragmentSequenceTrace junk ω 100 readFoundPayloadStages 20 m c := by
    change FragmentSequenceTrace junk ω 100 [preparePayloadRead, readSlottedKey, returnPayloadRead]
      (9 + (8 + (3 + 0))) m c
    refine .consChecked (by decide) (by decide) hret (congrArg Config.status ha) ?_
    rw [ha]
    refine .consChecked (by decide) (by decide) aRet bH
      (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc) ?_)
    rw [hc]
    exact .nil _
  have hOut : out = ⟨(linkSequence 100 0 readFoundPayloadStages).length, c, .halted⟩ :=
    trace.halt junk ω 100
  rw [hOut]
  refine ⟨rfl, bHeap, bNext, bCoin, ?_, ?_⟩
  · simpa [c, Mem.setReg, Function.update] using (bKeep 10 (by decide)).trans aStash
  · simpa [c, Mem.setReg, Function.update] using bRead

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3100000 in
/-- An exact heap lookup returns the one-based rank and the payload kept
at the corresponding physical slot, or two zero words if absent.
Register 89 supplies the companion payload-block pointer. -/
theorem lookupFusionPayload_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ) (payloads : List (Val w))
    (addr keyAddr dataAddr x r s : ℕ) (hw : 5 ≤ w) (hV : L.Valid w)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hData : SlottedPayloadBlock m dataAddr slots payloads) (hAlign : payloads.length = keys.length)
    (hptr : m.regs 8 = .ptr addr) (hPayPtr : m.regs 89 = .ptr dataAddr)
    (hin : m.regs 28 = .word (BitVec.ofNat w x)) (hx : x < 2 ^ w)
    (hcols : FusionTrie.Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let out := run junk lookupFusionPayload ω ⟨0, m, .running⟩ 168
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ((x ∉ keys ∧ out.mem.regs 0 = .word 0 ∧ out.mem.regs 1 = .word 0) ∨
        ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧
          out.mem.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧
          out.mem.regs 1 = payloads[i]'(hAlign.symm ▸ hi)) := by
  intro out
  let start := (m.setReg 85 (m.regs 8)).setReg 100 (.word 1)
  have hz : w ≠ 0 := by omega
  have startRet : start.regs 100 ≠ .word 0 := by simp [start, Mem.setReg, hz]
  have startPtr : start.regs 8 = .ptr addr := by simpa [start, Mem.setReg, Function.update] using hptr
  have startIn : start.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hin
  have startNode : SlottedHeapNode start addr keyAddr L keys slots r s head :=
    ⟨hnode.header, hnode.headerSize, hnode.firstWords, hnode.secondWords, hnode.matchingWords,
      hnode.mask, hnode.pointer, hnode.slotWord, hnode.slotWidth, hnode.keyBlock.copy rfl⟩
  let a := run junk lookupSlottedHeapNode ω ⟨0, start, .running⟩ 144
  obtain ⟨aH, aAns, aHeap, aNext, aCoin⟩ :=
    lookupSlottedHeapNode_correct junk ω start L keys slots addr keyAddr r s x head
      hw hV startNode startPtr startIn hx hcols hwidth hrw hfit hs hfitS hslot
  have aFrame (r : ℕ) (hr : 35 ≤ r) : a.mem.regs r = start.regs r :=
    run_preserves_high junk ω (show writesBelow lookupSlottedHeapNode 35 = true by decide)
      ⟨0, start, .running⟩ 144 r hr
  have aRet : a.mem.regs 100 ≠ .word 0 := by rwa [aFrame 100 (by decide)]
  have aPtr : a.mem.regs 85 = .ptr addr := by
    rw [aFrame 85 (by decide)]
    simpa [start, Mem.setReg, Function.update] using hptr
  have aPayPtr : a.mem.regs 89 = .ptr dataAddr := by
    rw [aFrame 89 (by decide)]
    simpa [start, Mem.setReg, Function.update] using hPayPtr
  have hFirst : run junk lookupFusionPayload ω ⟨0, m, .running⟩ 2 = ⟨2, start, .running⟩ := by
    simp [run, Function.iterate_succ_apply', step, lookupFusionPayload, payloadLookupPrefix,
      payloadLookupPrologue, start]
  have tr : FragmentSequenceTrace junk ω 100 [lookupSlottedHeapNode] 144 start a.mem :=
    .consChecked (by decide) (by decide) startRet aH (.nil _)
  have hDispatch (hswitch : (run junk (if a.mem.regs 0 = .word 0 then absentPayload else readFoundPayload)
      ω ⟨0, a.mem, .running⟩ 21).status = .halted) :
      out = offsetConfig (payloadLookupPrefix.length + 1 +
          if a.mem.regs 0 = .word 0 then 0 else absentPayload.length)
        (run junk (if a.mem.regs 0 = .word 0 then absentPayload else readFoundPayload)
          ω ⟨0, a.mem, .running⟩ 21) := by
    change run junk lookupFusionPayload ω ⟨0, m, .running⟩ 168 = _
    rw [show 168 = 2 + (144 + (1 + 21)) by decide, run_add_steps, hFirst]
    simpa only [lookupFusionPayload, payloadLookupPrefix, List.append_nil,
      show payloadLookupPrologue.length = 2 by rfl] using
      tr.dispatchHalt junk ω 100 0 payloadLookupPrologue absentPayload readFoundPayload [] 21
        (checkLinkedFragment_sound (ret := 200) (by decide)).1
        (checkLinkedFragment_sound (ret := 200) (by decide)).1 (by decide) (by decide) hswitch
  rcases aAns with ⟨hAbsent, hZero⟩ | ⟨i, hi, he, hRank⟩
  · change a.mem.regs 0 = .word 0 at hZero
    have hSwitch : (run junk (if a.mem.regs 0 = .word 0 then absentPayload else readFoundPayload)
        ω ⟨0, a.mem, .running⟩ 21).status = .halted := by
      simp only [if_pos hZero, absentPayload_state]
    simp only [hDispatch hSwitch, if_pos hZero, absentPayload_state, offsetConfig]
    exact ⟨trivial, aHeap, aNext, aCoin, Or.inl ⟨hAbsent, hZero, by simp [Mem.setReg]⟩⟩
  · have hkeys : keys.length ≤ w :=
      (show keys.length ≤ r * keys.length by
        simpa using Nat.mul_le_mul_right keys.length (show 1 ≤ r by omega)).trans hfit
    have hRankFit := (Nat.succ_le_of_lt hi).trans_lt (hkeys.trans_lt Nat.lt_two_pow_self)
    have hNonzero : a.mem.regs 0 ≠ .word 0 := by
      rw [hRank]
      intro hh
      have hz := congrArg BitVec.toNat (Val.word.inj hh)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRankFit] at hz
    have hip : i < payloads.length := hAlign.symm ▸ hi
    obtain ⟨bH, bHeap, bNext, bCoin, bRank, bPay⟩ :=
      readFoundPayload_correct junk ω a.mem head addr dataAddr slots payloads s i hip hw hs hfitS hslot
        ((congrFun aHeap addr).trans hnode.header) hnode.headerSize hnode.slotWord hnode.slotWidth
        (hData.copy aHeap) aPtr aPayPtr aRet hRank
    have hSwitch : (run junk (if a.mem.regs 0 = .word 0 then absentPayload else readFoundPayload)
        ω ⟨0, a.mem, .running⟩ 21).status = .halted := by
      simpa only [if_neg hNonzero] using bH
    simp only [hDispatch hSwitch, if_neg hNonzero, offsetConfig]
    exact ⟨bH, bHeap.trans aHeap, bNext.trans aNext, bCoin.trans aCoin, Or.inr ⟨i, hi, he, bRank, bPay⟩⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionSearchNode.aligned {w : ℕ} {m : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) :
    payloads.length = keys.length := by
  obtain ⟨_, _, _, hRows⟩ := h.payloadBlock.contents
  exact hRows.length_eq.symm.trans h.node.keyBlock.length_eq

def FusionSearchNode.copy {w : ℕ} {m a : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) (he : a.heap = m.heap) :
    FusionSearchNode a addr dataAddr keys payloads where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := ⟨(congrFun he addr).trans h.node.header, h.node.headerSize, h.node.firstWords,
    h.node.secondWords, h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord,
    h.node.slotWidth, h.node.keyBlock.copy he⟩
  payloadBlock := h.payloadBlock.copy he
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

private theorem rank_mono (keys : Finset ℕ) {x y : ℕ} (h : x ≤ y) : keyRank keys x ≤ keyRank keys y := by
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans_le h⟩

theorem rank_fence_iff (keys : List ℕ) (hs : keys.Pairwise (· < ·)) (x j : ℕ) (hj : j < keys.length) :
    j < keyRank keys.toFinset x ↔ keys[j] < x := by
  have hRank := strict_rank_at_row keys hs j hj
  constructor
  · intro hlt
    by_contra! hGe
    exact (Nat.not_lt_of_ge (hRank ▸ rank_mono keys.toFinset hGe)) hlt
  · intro hlt
    rw [← hRank]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hk, hlt'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, hlt'.trans hlt⟩
    · intro he
      have hm : keys[j] ∈ keys.toFinset.filter (· < x) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hj), hlt⟩
      rw [← he] at hm
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2

theorem rank_below_fence {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x upper : ℕ}
    (hu : upper ∈ keys) (hx : x ≤ upper) : keyRank keys.toFinset x < keys.length := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hu
  apply LT.lt.trans_le' hj
  rw [← strict_rank_at_row keys hs j hj]
  exact rank_mono _ (he ▸ hx)

theorem rank_fence_contains {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x : ℕ}
    (hi : keyRank keys.toFinset x < keys.length) : x ≤ keys[keyRank keys.toFinset x] :=
  Nat.le_of_not_gt (fun h => Nat.lt_irrefl _ ((rank_fence_iff keys hs x _ hi).mpr h))

private theorem incrementFusionRank_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (i : ℕ) (hi : m.regs 0 = .word (BitVec.ofNat w i)) :
    run junk incrementFusionRank ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 4 (.word 1)).setReg 0 (.word (BitVec.ofNat w (i + 1))), .halted⟩ := by
  have hAdd : BitVec.ofNat w (i + 1) = BitVec.ofNat w i + 1#w := BitVec.ofNat_add i 1
  simp [incrementFusionRank, run, Function.iterate_succ_apply', step, Mem.setReg, Function.update,
    BinOp.eval, hi, hAdd]

attribute [local irreducible] run

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
/-- Strict rank picks the first upper fence at least as large as the
query, and the packed slot list locates its saved child pointer. -/
theorem routeFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr dataAddr x : ℕ) (fences children : List ℕ)
    (h : FusionSearchNode m addr dataAddr fences (children.map fun j => .ptr j))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hi : keyRank fences.toFinset x < fences.length)
    (hptr : m.regs 8 = .ptr addr) (hData : m.regs 89 = .ptr dataAddr)
    (hinput : m.regs 28 = .word (BitVec.ofNat w x)) :
    let rank := keyRank fences.toFinset x
    let out := run junk routeFusionNode ω ⟨0, m, .running⟩ 231
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 1 = .ptr (children[rank]'(by have he := h.aligned; simp at he; omega)) := by
  intro i out
  let start := (m.setReg 85 (m.regs 8)).setReg 100 (.word 1)
  have h0 : w ≠ 0 := by omega
  have startRet : start.regs 100 ≠ .word 0 := by simp [start, Mem.setReg, h0]
  have startPtr : start.regs 8 = .ptr addr := by simpa [start, Mem.setReg, Function.update] using hptr
  have startInput : start.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hinput
  have hNonempty : fences ≠ [] := fun hf => by rw [hf] at hi; simp at hi
  let a := run junk rankSlottedHeapNode ω ⟨0, start, .running⟩ 204
  obtain ⟨aH, aRank, aHeap, aNext, aCoin⟩ :=
    rankSlottedHeapNode_correct junk ω start h.layout fences h.slots addr h.keyAddr h.rowWidth h.slotWidth x h.head
      hw h.valid (h.copy (a := start) rfl).node startPtr startInput hx hNonempty h.sorted h.covers h.columnsFit
      h.rowWidthFit h.rowsFit h.slotWidthPositive h.slotsFit h.slotBound
  have aKeep (j : ℕ) (hj : 35 ≤ j) : a.mem.regs j = start.regs j :=
    run_preserves_high junk ω (show writesBelow rankSlottedHeapNode 35 = true by decide)
      ⟨0, start, .running⟩ 204 j hj
  have aRet : a.mem.regs 100 ≠ .word 0 := by rwa [aKeep 100 (by decide)]
  have aPtr : a.mem.regs 85 = .ptr addr := by
    rw [aKeep 85 (by decide)]
    simpa [start, Mem.setReg, Function.update] using hptr
  have aData : a.mem.regs 89 = .ptr dataAddr := by
    rw [aKeep 89 (by decide)]
    simpa [start, Mem.setReg, Function.update] using hData
  let b := (a.mem.setReg 4 (.word 1)).setReg 0 (.word (BitVec.ofNat w (i + 1)))
  have hb : run junk incrementFusionRank ω ⟨0, a.mem, .running⟩ 3 = ⟨2, b, .halted⟩ :=
    incrementFusionRank_state junk ω a.mem i aRank
  have bRet : b.regs 100 ≠ .word 0 := by simpa [b, Mem.setReg, Function.update] using aRet
  let c := run junk readFoundPayload ω ⟨0, b, .running⟩ 21
  obtain ⟨cH, cHeap, cNext, cCoin, _, cPtr⟩ :=
    readFoundPayload_correct junk ω b h.head addr dataAddr h.slots (children.map fun j => .ptr j)
      h.slotWidth i (h.aligned.symm ▸ hi) hw h.slotWidthPositive h.slotsFit h.slotBound
      ((congrFun aHeap addr).trans h.node.header) h.node.headerSize h.node.slotWord h.node.slotWidth
      (h.payloadBlock.copy aHeap) (by simpa [b, Mem.setReg, Function.update] using aPtr)
      (by simpa [b, Mem.setReg, Function.update] using aData) bRet (by simp [b, Mem.setReg])
  have tr : FragmentSequenceTrace junk ω 100 routeFusionStages 228 start c.mem := by
    change FragmentSequenceTrace junk ω 100 [rankSlottedHeapNode, incrementFusionRank, readFoundPayload]
      (204 + (3 + (21 + 0))) start c.mem
    refine .consChecked (by decide) (by decide) startRet aH ?_
    refine .consChecked (by decide) (by decide) aRet (congrArg Config.status hb) ?_
    rw [hb]
    exact .consChecked (by decide) (by decide) bRet cH (.nil _)
  have hFirst : run junk routeFusionNode ω ⟨0, m, .running⟩ 2 = ⟨2, start, .running⟩ := by
    simp [run, Function.iterate_succ_apply', step, routeFusionNode, routeFusionPrologue, start]
  have hOut : out = ⟨2 + (linkSequence 100 2 routeFusionStages).length, c.mem, .halted⟩ := by
    change run junk routeFusionNode ω ⟨0, m, .running⟩ 231 = _
    rw [show 231 = 2 + 229 by decide, run_add_steps, hFirst]
    exact tr.haltAt junk ω 100 routeFusionPrologue
  rw [hOut]
  exact ⟨rfl, cHeap.trans aHeap, cNext.trans aNext, cCoin.trans aCoin, by simpa [i] using cPtr⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionTreeDescriptor.copy {w : ℕ} {m a : Mem w} {entry head payload : ℕ} {internal : Bool}
    (h : FusionTreeDescriptor m entry head payload internal) (he : a.heap = m.heap) :
    FusionTreeDescriptor a entry head payload internal := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

theorem FusionTreeRep.copy {w : ℕ} {m a : Mem w} {minDegree entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m minDegree entry height upper rows) (he : a.heap = m.heap) :
    FusionTreeRep a minDegree entry height upper rows := by
  induction h with
  | leaf desc node upperBound => exact .leaf (desc.copy he) (node.copy he) upperBound
  | branch desc node lastFence aligned enoughChildren nonempty ranges subtrees ih =>
    exact .branch (desc.copy he) (node.copy he) lastFence aligned enoughChildren nonempty ranges ih

/-- For a query in the node's range, an entry can occur in the selected
child exactly when it occurs in the branch's logical entries. -/
theorem rank_partitions_lookup {w : ℕ} (fences : List ℕ) (children : List (ℕ × List (ℕ × Val w)))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    (x : ℕ) (value : Val w) (hi : keyRank fences.toFinset x < children.length) :
    (x, value) ∈ children[keyRank fences.toFinset x].2 ↔ (x, value) ∈ children.flatMap Prod.snd := by
  let i := keyRank fences.toFinset x
  constructor
  · intro hx
    exact List.mem_flatMap.mpr ⟨children[i], List.getElem_mem hi, hx⟩
  · intro hx
    obtain ⟨ch, hCh, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hCh
    have hx' : (x, value) ∈ children[j].2 := he.symm ▸ hx
    obtain ⟨hup, hlo⟩ := ranges j hj (x, value) hx'
    have hji : ¬j < i := by
      intro hc
      exact Nat.not_lt_of_ge hup ((rank_fence_iff fences hs x j (aligned ▸ hj)).mp hc)
    have hij : ¬i < j := by
      intro hc
      exact Nat.not_lt_of_ge (rank_fence_contains hs (aligned ▸ hi)) (hlo i hc)
    have heq : j = i := by omega
    subst j
    exact hx'

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def loadedTreeDescriptor {w : ℕ} (m : Mem w) (B : Block w) : Mem w :=
  let a := (m.setReg 7 (.word 0)).setReg 152 (B.data 0)
  let b := (a.setReg 7 (.word 1)).setReg 8 (B.data 1)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 2))).setReg 89 (B.data 2)
  c.setReg 28 (m.regs 151)

private theorem loadFusionTreeDescriptor_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry : ℕ) (B : Block w) (hw : 5 ≤ w) (hB : m.heap entry = some B) (hsize : 3 ≤ B.size)
    (hptr : m.regs 150 = .ptr entry) :
    run junk loadFusionTreeDescriptor ω ⟨0, m, .running⟩ 8 =
      ⟨7, loadedTreeDescriptor m B, .halted⟩ := by
  have h3 : 3 ≤ 2 ^ w :=
    (show 3 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 3) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h3)]
  simp [run, Function.iterate_succ_apply', step, loadFusionTreeDescriptor, loadedTreeDescriptor,
    Mem.setReg, Function.update, hptr, hB, -BitVec.toNat_ofNat,
    hNat 0 (by decide), hNat 1 (by decide), hNat 2 (by decide),
    show 0 < B.size by omega, show 1 < B.size by omega, show 2 < B.size by omega]

attribute [local irreducible] run fusionTreeLookup

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fusionTreeLookup_enter {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry addr dataAddr : ℕ) (internal : Bool) (query : Val w)
    (hw : 5 ≤ w) (hDesc : FusionTreeDescriptor m entry addr dataAddr internal)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = query) (hRet : m.regs 200 ≠ .word 0) :
    ∃ t ≤ 9, ∃ a : Mem w,
      run junk fusionTreeLookup ω ⟨2, m, .running⟩ t =
        ⟨if internal then fusionTreeBranchPrefix.length else fusionTreeLeafPrefix.length, a, .running⟩ ∧
      a.heap = m.heap ∧ a.next = m.next ∧ a.coin = m.coin ∧
      a.regs 8 = .ptr addr ∧ a.regs 89 = .ptr dataAddr ∧
      a.regs 28 = query ∧ a.regs 151 = query ∧ a.regs 200 ≠ .word 0 := by
  obtain ⟨B, hB, hSize, hTag, hAddr, hPayload⟩ := hDesc.cells
  let a := loadedTreeDescriptor m B
  have ha : run junk loadFusionTreeDescriptor ω ⟨0, m, .running⟩ 8 = ⟨7, a, .halted⟩ :=
    loadFusionTreeDescriptor_state junk ω m entry B hw hB hSize hEntry
  have tr : FragmentSequenceTrace junk ω 200 [loadFusionTreeDescriptor] 8 m a := by
    change FragmentSequenceTrace junk ω 200 [loadFusionTreeDescriptor] (8 + 0) m a
    refine .consChecked (by decide) (by decide) hRet (congrArg Config.status ha) ?_
    rw [ha]
    exact .nil _
  let post := [.bnz 152 (fusionTreeLoadedPrefix.length + 1 + lookupFusionPayload.length)] ++
    lookupFusionPayload.map (Instr.relocated fusionTreeLeafPrefix.length) ++
    routeFusionNode.map
      (Instr.linked fusionTreeBranchPrefix.length 200 (fusionTreeBranchPrefix.length + routeFusionNode.length)) ++
    fusionTreeRepeat
  have hCode : fusionTreeLookup = fusionTreePrologue ++ linkSequence 200 2 [loadFusionTreeDescriptor] ++ post := by
    simp only [fusionTreeLookup, fusionTreeBranchPrefix, fusionTreeLeafPrefix, fusionTreeLoadedPrefix, post,
      List.append_assoc]
  obtain ⟨t, ht, htRun⟩ := tr.link junk ω 200 fusionTreePrologue post
  have hPrologue : fusionTreePrologue.length = 2 := rfl
  have hAt : run junk fusionTreeLookup ω ⟨2, m, .running⟩ t =
      ⟨fusionTreeLoadedPrefix.length, a, .running⟩ := by
    rw [hCode]
    simpa only [fusionTreeLoadedPrefix, List.length_append, hPrologue] using htRun
  have hJump : fusionTreeLookup[fusionTreeLoadedPrefix.length]? =
      some (.bnz 152 fusionTreeBranchPrefix.length) := by
    have hBranch : fusionTreeBranchPrefix.length = fusionTreeLoadedPrefix.length + 1 + lookupFusionPayload.length := by
      simp [fusionTreeBranchPrefix, fusionTreeLeafPrefix] <;> omega
    rw [hCode, List.append_assoc, show fusionTreeLoadedPrefix.length =
      (fusionTreePrologue ++ linkSequence 200 2 [loadFusionTreeDescriptor]).length by rfl]
    rw [← List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp [post, hBranch] <;> omega
  have hLeaf : fusionTreeLeafPrefix.length = fusionTreeLoadedPrefix.length + 1 := by simp [fusionTreeLeafPrefix]
  have hZero : a.regs 152 = .word (0#w) ↔ internal = false := by
    have ht : a.regs 152 = .word (if internal then 1 else 0) := by
      simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hTag
    have hw0 : w ≠ 0 := by omega
    cases internal <;> simp [ht, hw0]
  have hStep : run junk fusionTreeLookup ω ⟨fusionTreeLoadedPrefix.length, a, .running⟩ 1 =
        ⟨if internal then fusionTreeBranchPrefix.length else fusionTreeLeafPrefix.length, a, .running⟩ := by
    cases internal
    · have hz := hZero.mpr rfl
      simp [run, step, hJump, hLeaf, hz]
    · have hn : a.regs 152 ≠ .word (0#w) := fun h => Bool.noConfusion (hZero.mp h)
      simp [run, step, hJump, hn]
  refine ⟨t + 1, by omega, a, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_add_steps, hAt, hStep]
  · simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hAddr
  · simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hPayload
  · simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hQuery
  · simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hQuery
  · simpa [a, loadedTreeDescriptor, Mem.setReg, Function.update] using hRet

set_option maxRecDepth 10000 in
theorem fusionTreeLookup_leaf {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    let out := run junk lookupFusionPayload ω ⟨0, m, .running⟩ 168
    run junk fusionTreeLookup ω ⟨fusionTreeLeafPrefix.length, m, .running⟩ 168 =
      offsetConfig fusionTreeLeafPrefix.length out := by
  let post := routeFusionNode.map
    (Instr.linked fusionTreeBranchPrefix.length 200 (fusionTreeBranchPrefix.length + routeFusionNode.length)) ++
    fusionTreeRepeat
  simpa only [fusionTreeLookup, fusionTreeBranchPrefix, post, List.append_assoc, offsetConfig, Nat.add_zero] using
    run_closed_relocated junk ω fusionTreeLeafPrefix lookupFusionPayload post ⟨0, m, .running⟩ 168
      (checkLinkedFragment_sound (ret := 200) (by decide)).1
      (by change 0 < lookupFusionPayload.length; decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fusionTreeLookup_follow {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (child : ℕ) (query : Val w)
    (hQuery : m.regs 151 = query) (hRet : m.regs 200 ≠ .word 0)
    (hH : (run junk routeFusionNode ω ⟨0, m, .running⟩ 231).status = .halted)
    (hChild : (run junk routeFusionNode ω ⟨0, m, .running⟩ 231).mem.regs 1 = .ptr child) :
    let b := (run junk routeFusionNode ω ⟨0, m, .running⟩ 231).mem
    ∃ t ≤ 233, ∃ a : Mem w,
      run junk fusionTreeLookup ω ⟨fusionTreeBranchPrefix.length, m, .running⟩ t = ⟨2, a, .running⟩ ∧
      a.heap = b.heap ∧ a.next = b.next ∧ a.coin = b.coin ∧
      a.regs 150 = .ptr child ∧ a.regs 151 = query ∧ a.regs 200 ≠ .word 0 := by
  intro b
  let dst := fusionTreeBranchPrefix.length + routeFusionNode.length
  obtain ⟨t, ht, htRun⟩ :=
    link_halting_fragment junk ω fusionTreeBranchPrefix routeFusionNode fusionTreeRepeat
      200 dst 231 ⟨0, m, .running⟩ (by change 0 < routeFusionNode.length; decide) rfl
      (checkLinkedFragment_sound (ret := 200) (by decide)).1
      (checkLinkedFragment_sound (ret := 200) (by decide)).2 hRet hH
  have hRun : run junk fusionTreeLookup ω ⟨fusionTreeBranchPrefix.length, m, .running⟩ t =
      ⟨dst, b, .running⟩ := by
    simpa only [fusionTreeLookup, offsetConfig, Nat.add_zero, b] using htRun
  have bKeep (j : ℕ) (hj : 101 ≤ j) : b.regs j = m.regs j :=
    run_preserves_high junk ω (show writesBelow routeFusionNode 101 = true by decide) ⟨0, m, .running⟩ 231 j hj
  have bRet : b.regs 200 ≠ .word 0 := by rwa [bKeep 200 (by decide)]
  have hInstr (i : ℕ) : fusionTreeLookup[dst + i]? = fusionTreeRepeat[i]? := by
    unfold fusionTreeLookup
    have hd : (fusionTreeBranchPrefix ++ routeFusionNode.map
        (Instr.linked fusionTreeBranchPrefix.length 200 dst)).length = dst := by simp [dst]
    rw [List.getElem?_append_right (show (fusionTreeBranchPrefix ++ routeFusionNode.map
        (Instr.linked fusionTreeBranchPrefix.length 200 dst)).length ≤ dst + i by rw [hd]; omega)]
    rw [hd, Nat.add_sub_cancel_left]
  have hbChild : b.regs 1 = .ptr child := hChild
  let a := b.setReg 150 (.ptr child)
  have hBack : run junk fusionTreeLookup ω ⟨dst, b, .running⟩ 2 = ⟨2, a, .running⟩ := by
    have h0 : fusionTreeLookup[dst]? = some (.mov 150 1) := by
      simpa only [Nat.add_zero, show fusionTreeRepeat[0]? = some (.mov 150 1) from rfl] using hInstr 0
    have h1 : fusionTreeLookup[dst + 1]? = some (.bnz 200 2) := hInstr 1
    have hNZ : b.regs 200 ≠ .word (0#w) := bRet
    simp [run, Function.iterate_succ_apply', step, h0, h1, a, Mem.setReg, Function.update, hbChild, hNZ]
  refine ⟨t + 2, by omega, a, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [run_add_steps, hRun, hBack]
  · simp [a, Mem.setReg]
  · simpa [a, Mem.setReg, Function.update] using (bKeep 151 (by decide)).trans hQuery
  · simpa [a, Mem.setReg, Function.update] using bRet

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem rank_partition_answer {w : ℕ} {m : Mem w} {a b : List (ℕ × Val w)} {x : ℕ}
    (h : ∀ val, (x, val) ∈ a ↔ (x, val) ∈ b) :
    FusionTreeAnswer a x m → FusionTreeAnswer b x m := by
  rintro (⟨hn, h0, h1⟩ | ⟨value, hm, h0, h1⟩)
  · exact Or.inl ⟨fun v hv => hn v ((h v).mpr hv), h0, h1⟩
  · exact Or.inr ⟨value, (h value).mp hm, h0, h1⟩

private theorem leaf_lookup_answer {w : ℕ} {m : Mem w} {rows : List (ℕ × Val w)} {x : ℕ}
    (hSize : rows.length ≤ w)
    (hLuc : (x ∉ rows.map Prod.fst ∧ m.regs 0 = .word 0 ∧ m.regs 1 = .word 0) ∨
      ∃ (i : ℕ) (hi : i < (rows.map Prod.fst).length), (rows.map Prod.fst)[i] = x ∧
        m.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧
        m.regs 1 = (rows.map Prod.snd)[i]'(by simpa using hi)) :
    FusionTreeAnswer rows x m := by
  rcases hLuc with ⟨hn, h0, h1⟩ | ⟨i, hi, he, h0, h1⟩
  · exact Or.inl ⟨fun value hv => hn (List.mem_map.mpr ⟨(x, value), hv, rfl⟩), h0, h1⟩
  · have hi' : i < rows.length := by simpa using hi
    have hf : rows[i].1 = x := by simpa using he
    have hBound := (Nat.succ_le_of_lt hi').trans_lt (hSize.trans_lt Nat.lt_two_pow_self)
    have hNonzero : m.regs 0 ≠ .word 0 := by
      rw [h0]
      intro hz
      have hv := congrArg BitVec.toNat (Val.word.inj hz)
      change (BitVec.ofNat w (i + 1)).toNat = 0 at hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound] at hv
      exact Nat.succ_ne_zero _ hv
    refine Or.inr ⟨rows[i].2, ?_, hNonzero, by simpa using h1⟩
    rw [← hf]
    exact List.getElem_mem hi'

attribute [local irreducible] run

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4800000 in
/-- A single looping Word-RAM program follows the certified child at each
internal level and performs the exact lookup at the final leaf. -/
theorem fusionTreeLookup_loop_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (minDegree entry height upper x : ℕ) (rows : List (ℕ × Val w))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hUpper : x ≤ upper)
    (hTree : FusionTreeRep m minDegree entry height upper rows)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = .word (BitVec.ofNat w x))
    (hRet : m.regs 200 ≠ .word 0) :
    ∃ t ≤ 177 + 242 * height,
      let out := run junk fusionTreeLookup ω ⟨2, m, .running⟩ t
      out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
        FusionTreeAnswer rows x out.mem := by
  induction height generalizing m entry upper rows with
  | zero =>
    cases hTree with
    | @leaf _ addr dataAddr _ _ hDesc hLeaf _ =>
      obtain ⟨t, ht, a, hEnter, aHeap, aNext, aCoin, aPtr, aData, aQuery, _, _⟩ :=
        fusionTreeLookup_enter junk ω m entry addr dataAddr false (.word (BitVec.ofNat w x))
          hw hDesc hEntry hQuery hRet
      let b := run junk lookupFusionPayload ω ⟨0, a, .running⟩ 168
      obtain ⟨bH, bHeap, bNext, bCoin, bAnswer⟩ :=
        lookupFusionPayload_correct junk ω a hLeaf.layout hLeaf.head (rows.map Prod.fst) hLeaf.slots
          (rows.map Prod.snd) addr hLeaf.keyAddr dataAddr x hLeaf.rowWidth hLeaf.slotWidth hw hLeaf.valid
          (hLeaf.copy (a := a) aHeap).node (hLeaf.payloadBlock.copy aHeap) (by simp) aPtr aData aQuery hx
          hLeaf.covers hLeaf.columnsFit hLeaf.rowWidthFit hLeaf.rowsFit hLeaf.slotWidthPositive
          hLeaf.slotsFit hLeaf.slotBound
      have hLen : rows.length ≤ w := by
        have hp : 1 ≤ hLeaf.rowWidth := by have hc := hLeaf.columnsFit; omega
        have h := (Nat.mul_le_mul_right rows.length hp)
        simp only [one_mul] at h
        exact h.trans (by simpa using hLeaf.rowsFit)
      have hAnswer : FusionTreeAnswer rows x b.mem := leaf_lookup_answer hLen bAnswer
      refine ⟨t + 168, by omega, ?_⟩
      change (run junk fusionTreeLookup ω ⟨2, m, .running⟩ (t + 168)).status = .halted ∧ _
      have hStart : run junk fusionTreeLookup ω ⟨2, m, .running⟩ t =
          ⟨fusionTreeLeafPrefix.length, a, .running⟩ := hEnter
      rw [run_add_steps, hStart, fusionTreeLookup_leaf]
      exact ⟨bH, bHeap.trans aHeap, bNext.trans aNext, bCoin.trans aCoin, hAnswer⟩
  | succ height ih =>
    cases hTree with
    | @branch _ addr dataAddr _ _ fences children hDesc hNode hLast hAlign hDegree hNonempty hRange subtrees =>
      let i := keyRank fences.toFinset x
      have hi : i < fences.length := rank_below_fence hNode.sorted (List.mem_of_getLast? hLast) hUpper
      have hc : i < children.length := hAlign.symm ▸ hi
      obtain ⟨t, ht, a, hEnter, aHeap, aNext, aCoin, aPtr, aData, aQuery, aSaved, aRet⟩ :=
        fusionTreeLookup_enter junk ω m entry addr dataAddr true (.word (BitVec.ofNat w x))
          hw hDesc hEntry hQuery hRet
      let b := run junk routeFusionNode ω ⟨0, a, .running⟩ 231
      obtain ⟨bH, bHeap, bNext, bCoin, bPtr⟩ :=
        routeFusionNode_correct junk ω a addr dataAddr x fences (children.map Prod.fst)
          (by simpa only [List.map_map, Function.comp_def] using hNode.copy aHeap) hw hx hi aPtr aData aQuery
      have hbPtr : b.mem.regs 1 = .ptr children[i].1 := by simpa only [i, List.getElem_map] using bPtr
      obtain ⟨u, hu, c, hFollow, cHeap, cNext, cCoin, cPtr, cSaved, cRet⟩ :=
        fusionTreeLookup_follow junk ω a children[i].1 (.word (BitVec.ofNat w x)) aSaved aRet bH hbPtr
      have cMem : c.heap = m.heap := cHeap.trans (bHeap.trans aHeap)
      obtain ⟨n, hn, nH, nHeap, nNext, nCoin, nAnswer⟩ :=
        ih c children[i].1 fences[i] children[i].2 (rank_fence_contains hNode.sorted hi)
          ((subtrees i hc).copy cMem) cPtr cSaved cRet
      have hAnswer := rank_partition_answer (fun val => rank_partitions_lookup fences children
        hNode.sorted hAlign hRange x val hc) nAnswer
      refine ⟨t + (u + n), by omega, ?_⟩
      change (run junk fusionTreeLookup ω ⟨2, m, .running⟩ (t + (u + n))).status = .halted ∧ _
      have hStart : run junk fusionTreeLookup ω ⟨2, m, .running⟩ t =
          ⟨fusionTreeBranchPrefix.length, a, .running⟩ := hEnter
      rw [run_add_steps, hStart, run_add_steps, hFollow]
      exact ⟨nH, nHeap.trans cMem, nNext.trans (cNext.trans (bNext.trans aNext)),
        nCoin.trans (cCoin.trans (bCoin.trans aCoin)), hAnswer⟩

set_option maxRecDepth 14000 in
theorem fusionTreeLookup_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (minDegree entry height upper x : ℕ) (rows : List (ℕ × Val w))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hUpper : x ≤ upper)
    (hTree : FusionTreeRep m minDegree entry height upper rows)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * height)
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      FusionTreeAnswer rows x out.mem := by
  intro out
  let start := (m.setReg 151 (m.regs 28)).setReg 200 (.word 1)
  have h0 : w ≠ 0 := by omega
  have startEntry : start.regs 150 = .ptr entry := by simpa [start, Mem.setReg, Function.update] using hEntry
  have startQuery : start.regs 151 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hQuery
  have startRet : start.regs 200 ≠ .word 0 := by simp [start, Mem.setReg, h0]
  have hFirst : run junk fusionTreeLookup ω ⟨0, m, .running⟩ 2 = ⟨2, start, .running⟩ := by
    simp [run, Function.iterate_succ_apply', step, fusionTreeLookup, fusionTreeBranchPrefix,
      fusionTreeLeafPrefix, fusionTreeLoadedPrefix, fusionTreePrologue, start]
  obtain ⟨t, ht, hH, hHeap, hNext, hCoin, hAnswer⟩ :=
    fusionTreeLookup_loop_correct junk ω start minDegree entry height upper x rows hw hx hUpper
      (hTree.copy rfl) startEntry startQuery startRet
  have hOut : out = run junk fusionTreeLookup ω ⟨2, start, .running⟩ t := by
    change run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * height) = _
    rw [show 179 + 242 * height = 2 + (t + (177 + 242 * height - t)) by omega, run_add_steps, hFirst,
      run_add_steps, run_stable _ _ _ _ (by rw [hH]; decide)]
  rw [hOut]
  exact ⟨hH, hHeap, hNext, hCoin, hAnswer⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem flatMap_length_at_least {α β : Type*} (xs : List α) (rows : α → List β)
    (low : ℕ) (h : ∀ c ∈ xs, low ≤ (rows c).length) :
    xs.length * low ≤ (xs.flatMap rows).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa only [List.length_cons, List.flatMap_cons, List.length_append, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add hh ht

/-- Minimum fanout bounds height by the logarithm of the live entry count.
An empty leaf is allowed at the root. -/
theorem FusionTreeRep.minDegree_pow_le_size {w : ℕ} {m : Mem w} {b entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m b entry height upper rows) (hb : 0 < b) :
    b ^ height ≤ max 1 rows.length := by
  induction h with
  | leaf => simpa using (le_max_left 1 _)
  | @branch _ _ _ _ n fences subtree desc node lastFence aligned enoughChildren nonempty ranges subtrees ih =>
    have hLo (c : ℕ × List (ℕ × Val w)) (hc : c ∈ subtree) : b ^ n ≤ c.2.length := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hp := nonempty j hj
      simpa only [max_eq_right (Nat.succ_le_of_lt hp)] using ih j hj
    rw [Nat.pow_succ, Nat.mul_comm (b ^ n) b]
    exact (Nat.mul_le_mul_right _ enoughChildren).trans
      ((flatMap_length_at_least subtree Prod.snd (b ^ n) hLo).trans (le_max_right _ _))

theorem FusionTreeRep.height_le_log_size {w : ℕ} {m : Mem w} {b entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m b entry height upper rows) (hb : 1 < b) :
    height ≤ Nat.log b (max 1 rows.length) :=
  Nat.le_log_of_pow_le hb (h.minDegree_pow_le_size (Nat.zero_lt_of_lt hb))

/-- A polynomial-in-word-size minimum fanout turns the per-level bound
into a number of steps logarithmic in the live count to base word size. -/
theorem FusionTreeRep.height_lt_word_log {w : ℕ} {m : Mem w} {b d entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m b entry height upper rows) (hw : 1 < w) (hd : 0 < d)
    (hb : 1 < b) (hDegree : w ≤ b ^ d) :
    height < d * (Nat.log w (max 1 rows.length) + 1) := by
  let q := height / d
  have hPow : w ^ q ≤ max 1 rows.length :=
    (calc
      w ^ q ≤ (b ^ d) ^ q := Nat.pow_le_pow_left hDegree _
      _ = b ^ (d * q) := (pow_mul _ _ _).symm
      _ ≤ b ^ height := Nat.pow_le_pow_right hb.le (Nat.mul_div_le _ _)).trans
        (h.minDegree_pow_le_size (Nat.zero_lt_of_lt hb))
  have hQ : q ≤ Nat.log w (max 1 rows.length) := Nat.le_log_of_pow_le hw hPow
  have hLt : q < Nat.log w (max 1 rows.length) + 1 := Nat.lt_succ_of_le hQ
  exact ((Nat.div_lt_iff_lt_mul hd).mp hLt).trans_eq (Nat.mul_comm _ _)

attribute [local irreducible] run

theorem fusionTreeLookup_logarithmic_time {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hUpper : x ≤ upper) (hb : 1 < b)
    (hTree : FusionTreeRep m b entry height upper rows)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * Nat.log b (max 1 rows.length))
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      FusionTreeAnswer rows x out.mem := by
  intro out
  have hBound := hTree.height_le_log_size hb
  have hRun := fusionTreeLookup_correct junk ω m b entry height upper x rows hw hx hUpper hTree hEntry hQuery
  let t := 179 + 242 * height
  let t' := 179 + 242 * Nat.log b (max 1 rows.length)
  have hLe : t ≤ t' := by dsimp [t, t']; omega
  have hStop : (run junk fusionTreeLookup ω ⟨0, m, .running⟩ t).status ≠ .running := by
    change (run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * height)).status ≠ .running
    rw [hRun.1]
    decide
  have hOut : out = run junk fusionTreeLookup ω ⟨0, m, .running⟩ t := by
    change run junk fusionTreeLookup ω ⟨0, m, .running⟩ t' = _
    rw [show t' = t + (t' - t) by omega, run_add_steps, run_stable _ _ _ _ hStop]
  rw [hOut]
  exact hRun

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hUpper : x ≤ upper) (hb : 1 < b)
    (hTree : FusionTreeRep m b entry height upper rows)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * Nat.log b (max 1 rows.length))
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      FusionTreeAnswer rows x out.mem :=
  fusionTreeLookup_logarithmic_time junk ω m b entry height upper x rows hw hx hUpper hb hTree hEntry hQuery
