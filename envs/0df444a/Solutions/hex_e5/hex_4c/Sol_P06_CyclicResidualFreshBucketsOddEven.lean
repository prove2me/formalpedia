-- Prove2me | solution 1 for P06_CyclicResidualFreshBucketsOddEven
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:38:18.236704+00:00
-- url     : https://prove2.me/submissions/8a142361-559f-49b7-a83b-851915262ec8

import Definitions.hex_8d.hex_aa.Def_P06_CyclicResidualPadding

theorem list_find?_some_of_exists {α : Type} (l : List α) (pred : α → Bool)
    (hex : ∃ a, a ∈ l ∧ pred a = true) :
    ∃ a, l.find? pred = some a ∧ pred a = true := by
  induction l with
  | nil => simp at hex
  | cons x xs ih =>
      cases hpx : pred x with
      | true => exact ⟨x, by simp [List.find?, hpx], hpx⟩
      | false =>
          have htail : ∃ a, a ∈ xs ∧ pred a = true := by
            rcases hex with ⟨a, ha, hp⟩
            simp only [List.mem_cons] at ha
            rcases ha with hax | ha
            · subst a
              simp [hpx] at hp
            · exact ⟨a, ha, hp⟩
          obtain ⟨a, hfind, hpa⟩ := ih htail
          exact ⟨a, by simp [List.find?, hpx, hfind], hpa⟩

theorem residual_bound_and_total
    (F H L : Nat) (hF : 3 ≤ F) (hL : 1 ≤ L)
    (hSlots : H + 3 * L = 4 * F) :
    max (4 - H / F) 0 ≤ L ∧ 4 * F - H = 3 * L := by
  have hFpos : 0 < F := by omega
  have hH : H ≤ 4 * F := by omega
  have htotal : 4 * F - H = 3 * L := by omega
  constructor
  · by_cases hLarge : 4 ≤ L
    · have hBound : max (4 - H / F) 0 ≤ 4 := by
        apply Nat.max_le.mpr
        constructor
        · exact Nat.sub_le _ _
        · exact Nat.zero_le _
      omega
    · have hSmall : L ≤ 3 := by omega
      have hsplit : (4 - L) * F + L * F = 4 * F := by
        calc
          (4 - L) * F + L * F = ((4 - L) + L) * F := by rw [Nat.add_mul]
          _ = 4 * F := by congr 1 <;> omega
      have hmul := Nat.mul_le_mul_left L hF
      have hLF : 3 * L ≤ L * F := by
        have hmul' : 3 * L ≤ F * L := by
          simpa [Nat.mul_comm] using hmul
        simpa [Nat.mul_comm] using hmul'
      have hprod : (4 - L) * F ≤ H := by omega
      have hdiv : 4 - L ≤ H / F :=
        (Nat.le_div_iff_mul_le hFpos).2 hprod
      have hmax : max (4 - H / F) 0 = 4 - H / F := by
        simp
      rw [hmax]
      omega
  · exact htotal

theorem range_constant_sum (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [ih, Nat.succ_mul]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun x => f x + g x)).sum =
      (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem sum_range_indicator_lt (F r : Nat) (hr : r ≤ F) :
    ((List.range F).map (fun i => if i < r then 1 else 0)).sum = r := by
  induction F generalizing r with
  | zero =>
      have : r = 0 := by omega
      subst r
      simp
  | succ F ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      by_cases h : r ≤ F
      · have hih := ih r h
        have hlast : ¬ F < r := by omega
        simp [hlast, hih]
      · have hrEq : r = F + 1 := by omega
        subst r
        have hmap : (List.range F).map (fun i => if i < F + 1 then 1 else 0) =
            (List.range F).map (fun _ => 1) := by
          apply List.map_congr_left
          intro i hi
          have hiRange : i < F := List.mem_range.mp hi
          have hi' : i < F + 1 := by omega
          simp [hi']
        rw [hmap, range_constant_sum]
        simp



/-- A finite cyclic stream consists of complete cycles followed by its prefix. -/

theorem cyclic_mixed_stream_count (F H i : Nat) :
    (cyclicMixedStream F H).count i =
      (H / F) * (if i < F then 1 else 0) +
        (if i < H % F then 1 else 0) := by
  simp only [cyclicMixedStream, List.count_append, List.count_flatMap]
  have hRange : (List.range F).count i = if i < F then 1 else 0 := by
    simp [List.count_range]
  change ((List.range (H / F)).map
    (fun _ => (List.range F).count i)).sum +
      (List.range (H % F)).count i = _
  rw [hRange, range_constant_sum]
  simp [List.count_range]

theorem cyclic_mixed_stream_total_count (F H : Nat) (hF : 0 < F) :
    ((List.range F).map (fun i => (cyclicMixedStream F H).count i)).sum = H := by
  have hr : H % F ≤ F := Nat.le_of_lt (Nat.mod_lt H hF)
  have hcountEq :
      (List.range F).map (fun i => (cyclicMixedStream F H).count i) =
        (List.range F).map (fun i =>
          H / F * (if i < F then 1 else 0) +
            (if i < H % F then 1 else 0)) := by
    apply List.map_congr_left
    intro i hi
    rw [cyclic_mixed_stream_count]
  rw [hcountEq, sum_map_add]
  have hfull :
      ((List.range F).map (fun i => H / F * (if i < F then 1 else 0))).sum =
        F * (H / F) := by
    have heq :
        (List.range F).map (fun i => H / F * (if i < F then 1 else 0)) =
          (List.range F).map (fun _ => H / F) := by
      apply List.map_congr_left
      intro i hi
      simp [List.mem_range.mp hi]
    rw [heq, range_constant_sum]
  have hrem := sum_range_indicator_lt F (H % F) hr
  have hdiv := Nat.mod_add_div H F
  omega

theorem cyclic_mixed_stream_at_most_four (F H i : Nat)
    (hF : 0 < F) (hH : H ≤ 4 * F) :
    (cyclicMixedStream F H).count i ≤ 4 := by
  rw [cyclic_mixed_stream_count]
  have hdecomp : H % F + F * (H / F) = H := Nat.mod_add_div H F
  have hq4 : H / F ≤ 4 := by
    by_cases hq : H / F ≤ 4
    · exact hq
    · have hfive : 5 ≤ H / F := by omega
      have hmul := Nat.mul_le_mul_right F hfive
      have hmul' : 5 * F ≤ F * (H / F) := by
        simpa [Nat.mul_comm] using hmul
      omega
  by_cases hrem : i < H % F
  · have hirem : i < F := Nat.lt_trans hrem (Nat.mod_lt H hF)
    have hq3 : H / F ≤ 3 := by
      by_cases hq : H / F ≤ 3
      · exact hq
      · have hfour : 4 ≤ H / F := by omega
        have hmul := Nat.mul_le_mul_right F hfour
        have hmul' : 4 * F ≤ F * (H / F) := by
          simpa [Nat.mul_comm] using hmul
        omega
    simp [hrem, hirem]
    omega
  · by_cases hi : i < F
    · simp [hrem, hi]
      omega
    · simp [hrem, hi]

theorem cyclic_residual_counts_sum (F H L : Nat)
    (hF : 0 < F) (hL : 0 ≤ L)
    (hSlots : H + 3 * L = 4 * F) :
    (cyclicResidualCounts F H).sum = 3 * L := by
  have hH : H ≤ 4 * F := by omega
  have hCounts := cyclic_mixed_stream_total_count F H hF
  have hCancel :
      (List.range F).map (fun v =>
        (4 - (cyclicMixedStream F H).count v) +
          (cyclicMixedStream F H).count v) =
        (List.range F).map (fun _ => 4) := by
    apply List.map_congr_left
    intro v hv
    have hc := cyclic_mixed_stream_at_most_four F H v hF hH
    exact Nat.sub_add_cancel hc
  have hRel :
      (cyclicResidualCounts F H).sum +
          ((List.range F).map (fun v => (cyclicMixedStream F H).count v)).sum =
        4 * F := by
    unfold cyclicResidualCounts
    calc
      _ = ((List.range F).map (fun v =>
          (4 - (cyclicMixedStream F H).count v) +
            (cyclicMixedStream F H).count v)).sum := by
        rw [sum_map_add]
      _ = ((List.range F).map (fun _ => 4)).sum := by rw [hCancel]
      _ = 4 * F := by rw [range_constant_sum]; omega
  omega

theorem cyclic_residual_count_le (F H L v : Nat)
    (hF : 3 ≤ F) (hL : 0 ≤ L)
    (hSlots : H + 3 * L = 4 * F) (hv : v < F) :
    4 - (cyclicMixedStream F H).count v ≤ L := by
  have hFpos : 0 < F := by omega
  have hH : H ≤ 4 * F := by omega
  have hCountBound := cyclic_mixed_stream_at_most_four F H v hFpos hH
  have hLower : H / F ≤ (cyclicMixedStream F H).count v := by
    rw [cyclic_mixed_stream_count]
    simp [hv]
  by_cases hZero : L = 0
  · subst L
    have hEq : H = 4 * F := by omega
    have hDiv : H / F = 4 := by
      rw [hEq]
      simpa [Nat.mul_comm] using Nat.mul_div_cancel_left 4 hFpos
    omega
  · have hPositive : 1 ≤ L := by omega
    have hResidual := residual_bound_and_total F H L hF hPositive hSlots
    omega

/-- F=1 count equations: no single-old or all-fresh clauses are available. -/

theorem bucket_positions_three_and_in_bounds (L b : Nat)
    (hL : 0 < L) (hb : b < L) :
    (bucketPositions L b).length = 3 ∧
    b < 3 * L ∧ b + L < 3 * L ∧ b + 2 * L < 3 * L ∧
    b ≠ b + L ∧ b ≠ b + 2 * L ∧ b + L ≠ b + 2 * L := by
  constructor
  · rfl
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- Three positions in one round-robin bucket cannot belong to the same
contiguous variable block of length at most L. -/

theorem old_stub_blocks_cover_interval (deficits : List Nat)
    (start varId p : Nat) (hStart : start ≤ p)
    (hEnd : p < start + deficits.sum) :
    ∃ b, b ∈ oldStubBlocksFrom deficits start varId ∧
      ∃ k, k < b.size ∧ p = b.start + k := by
  induction deficits generalizing start varId p with
  | nil =>
      simp at hEnd
      omega
  | cons d ds ih =>
      simp only [List.sum_cons] at hEnd
      by_cases hHead : p < start + d
      · refine ⟨⟨varId, start, d⟩, ?_, p - start, ?_, ?_⟩
        · simp [oldStubBlocksFrom]
        · change p - start < d
          exact (Nat.sub_lt_iff_lt_add hStart).2 (by omega)
        · calc
            p = (p - start) + start := (Nat.sub_add_cancel hStart).symm
            _ = start + (p - start) := Nat.add_comm _ _
      · have hTailStart : start + d ≤ p := by omega
        have hTailEnd : p < (start + d) + ds.sum := by omega
        obtain ⟨b, hb, k, hk, hpos⟩ :=
          ih (start + d) (varId + 1) p hTailStart hTailEnd
        refine ⟨b, ?_, k, hk, hpos⟩
        simp [oldStubBlocksFrom, hb]

theorem stub_block_membership (b : OldStubBlock) (v p : Nat) :
    (v, p) ∈ stubsOfBlock b ↔
      v = b.varId ∧ ∃ k, k < b.size ∧ p = b.start + k := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, heq⟩
    have hk' : k < b.size := List.mem_range.mp hk
    simp only [Prod.mk.injEq] at heq
    exact ⟨heq.1.symm, k, hk', heq.2.symm⟩
  · rintro ⟨rfl, k, hk, rfl⟩
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem old_block_varId_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    varId ≤ b.varId := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact Nat.le_refl _
      · have h := ih (start + d) (varId + 1) b htail
        omega

theorem old_block_varId_unique (deficits : List Nat) (start varId : Nat)
    (b c : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hvar : b.varId = c.varId) : b = c := by
  induction deficits generalizing start varId b c with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hbCases : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      have hcCases : c = ⟨varId, start, d⟩ ∨
          c ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hc
      rcases hbCases with hbHead | hbTail
      · rcases hcCases with hcHead | hcTail
        · rw [hbHead, hcHead]
        · subst b
          have hge := old_block_varId_ge ds (start + d) (varId + 1) c hcTail
          have hvar' : varId = c.varId := by simpa using hvar
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          have hge := old_block_varId_ge ds (start + d) (varId + 1) b hbTail
          have hvar' : b.varId = varId := by simpa using hvar
          omega
        · exact ih (start + d) (varId + 1) b c hbTail hcTail hvar

theorem old_stub_block_start_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    start ≤ b.start := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact Nat.le_refl _
      · have h := ih (start + d) (varId + 1) b htail
        omega

theorem old_stub_blocks_overlap_same (deficits : List Nat)
    (start varId : Nat) (b c : OldStubBlock) (p : Nat)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hbp : b.start ≤ p ∧ p < b.start + b.size)
    (hcp : c.start ≤ p ∧ p < c.start + c.size) :
    b = c := by
  induction deficits generalizing start varId b c p with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hbCases : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      have hcCases : c = ⟨varId, start, d⟩ ∨
          c ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hc
      rcases hbCases with hbHead | hbTail
      · rcases hcCases with hcHead | hcTail
        · rw [hbHead, hcHead]
        · subst b
          change start ≤ p ∧ p < start + d at hbp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) c hcTail
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          change start ≤ p ∧ p < start + d at hcp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) b hbTail
          omega
        · exact ih (start + d) (varId + 1) b c p hbTail hcTail hbp hcp

theorem old_stub_owner_unique (deficits : List Nat) (v w p : Nat)
    (hv : (v, p) ∈ oldStubsByBlock deficits)
    (hw : (w, p) ∈ oldStubsByBlock deficits) : v = w := by
  change (v, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hv
  change (w, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hw
  rcases List.mem_flatMap.mp hv with ⟨b, hb, hvp⟩
  rcases List.mem_flatMap.mp hw with ⟨c, hc, hwp⟩
  rcases (stub_block_membership b v p).1 hvp with ⟨hvb, kb, hkb, hposb⟩
  rcases (stub_block_membership c w p).1 hwp with ⟨hwc, kc, hkc, hposc⟩
  have hbe : b.start ≤ p ∧ p < b.start + b.size := by omega
  have hce : c.start ≤ p ∧ p < c.start + c.size := by omega
  have hbc : b = c :=
    old_stub_blocks_overlap_same deficits 0 0 b c p hb hc hbe hce
  subst c
  exact hvb.trans hwc.symm

theorem same_old_variable_stubs_share_block (deficits : List Nat)
    (varId p q : Nat)
    (hp : (varId, p) ∈ oldStubsByBlock deficits)
    (hq : (varId, q) ∈ oldStubsByBlock deficits) :
    ∃ b, b ∈ oldStubBlocks deficits ∧
      ∃ kp kq, kp < b.size ∧ kq < b.size ∧
        p = b.start + kp ∧ q = b.start + kq := by
  change (varId, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hp
  change (varId, q) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hq
  rcases List.mem_flatMap.mp hp with ⟨b, hb, hbp⟩
  rcases List.mem_flatMap.mp hq with ⟨c, hc, hcq⟩
  rcases (stub_block_membership b varId p).1 hbp with ⟨hvb, kp, hkp, hposp⟩
  rcases (stub_block_membership c varId q).1 hcq with ⟨hvc, kq, hkq, hposq⟩
  have hbc : b.varId = c.varId := by
    exact hvb.symm.trans hvc
  have hEq : b = c :=
    old_block_varId_unique deficits 0 0 b c hb hc hbc
  subst c
  exact ⟨b, hb, kp, kq, hkp, hkq, hposp, hposq⟩

theorem separated_stub_positions_have_different_variables
    (deficits : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset) :
    ∀ varId, ¬ ((varId, left) ∈ oldStubsByBlock deficits ∧
      (varId, right) ∈ oldStubsByBlock deficits) := by
  intro varId hSame
  obtain ⟨b, hb, kleft, kright, hkleft, hkr, hleft, hright⟩ :=
    same_old_variable_stubs_share_block deficits varId left right hSame.1 hSame.2
  have hlen : b.size ≤ offset := Nat.le_trans (hMax b hb) hOffset
  have hleftStart : b.start ≤ left := by omega
  have hleftEnd : left < b.start + b.size := by omega
  have hrightStart : b.start ≤ right := by omega
  have hrightEnd : right < b.start + b.size := by omega
  omega

theorem old_stub_block_size_mem (deficits : List Nat)
    (start varId : Nat) (b : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    b.size ∈ deficits := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih (start + d) (varId + 1) b htail))

theorem old_stub_blocks_size_le (deficits : List Nat) (L : Nat)
    (hSize : ∀ n, n ∈ deficits → n ≤ L) :
    ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ L := by
  intro b hb
  exact hSize b.size (old_stub_block_size_mem deficits 0 0 b hb)

theorem old_stub_owner_mem (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    (oldStubOwner deficits p, p) ∈ oldStubsByBlock deficits := by
  obtain ⟨b, hb, k, hk, hpos⟩ :=
    old_stub_blocks_cover_interval deficits 0 0 p (by omega) (by simpa using hp)
  have hbStart : b.start ≤ p := by omega
  have hbEnd : p < b.start + b.size := by omega
  let pred : OldStubBlock → Bool := fun c =>
    decide (c.start ≤ p ∧ p < c.start + c.size)
  obtain ⟨c, hfind, hc⟩ := list_find?_some_of_exists
    (oldStubBlocks deficits) pred ⟨b, hb, by simp [pred, hbStart, hbEnd]⟩
  have howner : oldStubOwner deficits p = c.varId := by
    change (((oldStubBlocks deficits).find? pred).getD ⟨0, 0, 0⟩).varId = c.varId
    rw [hfind]
    rfl
  have hce : c.start ≤ p ∧ p < c.start + c.size := of_decide_eq_true hc
  have hk' : p - c.start < c.size := by omega
  have hpos' : p = c.start + (p - c.start) := by omega
  rw [howner]
  apply List.mem_flatMap.mpr
  refine ⟨c, ?_, ?_⟩
  · exact List.mem_of_find?_eq_some hfind
  · exact (stub_block_membership c c.varId p).2 ⟨rfl, p - c.start, hk', hpos'⟩

theorem old_stub_owner_separated_positions_distinct
    (deficits : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset)
    (hLeft : left < deficits.sum) (hRight : right < deficits.sum) :
    oldStubOwner deficits left ≠ oldStubOwner deficits right := by
  have hleftMem := old_stub_owner_mem deficits left hLeft
  have hrightMem := old_stub_owner_mem deficits right hRight
  intro heq
  have hright' : (oldStubOwner deficits left, right) ∈ oldStubsByBlock deficits := by
    rw [heq]
    exact hrightMem
  exact separated_stub_positions_have_different_variables deficits d left right
    offset hMax hSep hOffset (oldStubOwner deficits left)
    ⟨hleftMem, hright'⟩

theorem residual_fresh_only_clause_nodup (F H L b : Nat)
    (hF : 3 ≤ F) (hL : 1 ≤ L) (hSlots : H + 3 * L = 4 * F)
    (hb : b < L) :
    ([ Sum.inr (oldStubOwner (cyclicResidualCounts F H) b),
       Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + L)),
       Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + 2 * L))] :
      List (Sum Nat Nat)).Nodup := by
  have hsum := cyclic_residual_counts_sum F H L (by omega) (Nat.zero_le L) hSlots
  have hPositions := bucket_positions_three_and_in_bounds L b (by omega) hb
  have hleft : b < (cyclicResidualCounts F H).sum := by omega
  have hmiddle : b + L < (cyclicResidualCounts F H).sum := by omega
  have hright : b + 2 * L < (cyclicResidualCounts F H).sum := by omega
  have hDeficit : ∀ n, n ∈ cyclicResidualCounts F H → n ≤ L := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨v, hv, rfl⟩
    exact cyclic_residual_count_le F H L v hF (Nat.zero_le L) hSlots
      (List.mem_range.mp hv)
  have hMax := old_stub_blocks_size_le (cyclicResidualCounts F H) L hDeficit
  have h01 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L b (b + L) L hMax (by omega) (Nat.le_refl _) hleft hmiddle
  have h02 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L b (b + 2 * L) (2 * L) hMax (by omega)
      (by omega) hleft hright
  have h12 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L (b + L) (b + 2 * L) L hMax (by omega)
      (Nat.le_refl _) hmiddle hright
  simp [h01, h02, h12]

theorem residual_fresh_only_clause_family_length (F H L : Nat) :
    (residualFreshOnlyClauseFamily F H L).length = L := by
  simp [residualFreshOnlyClauseFamily]

theorem residual_fresh_only_clause_family_nodup
    (F H L : Nat) (hF : 3 ≤ F) (hL : 1 ≤ L)
    (hSlots : H + 3 * L = 4 * F)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ residualFreshOnlyClauseFamily F H L) :
    clause.Nodup := by
  rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
  exact residual_fresh_only_clause_nodup F H L b hF hL hSlots
    (List.mem_range.mp hb)

theorem solution : residualPaddingStatement := by
  intro F H L hF hL hSlots
  have hFpos : 0 < F := by omega
  have hLnonneg : 0 ≤ L := by omega
  have hsum := cyclic_residual_counts_sum F H L hFpos hLnonneg hSlots
  have hbound : ∀ v, v < F → 4 - (cyclicMixedStream F H).count v ≤ L := by
    intro v hv
    exact cyclic_residual_count_le F H L v hF hLnonneg hSlots hv
  have hlength := residual_fresh_only_clause_family_length F H L
  have hclauses : ∀ clause, clause ∈ residualFreshOnlyClauseFamily F H L →
      clause.length = 3 ∧ clause.Nodup := by
    intro clause hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    have hb' : b < L := List.mem_range.mp hb
    constructor
    · rfl
    · exact residual_fresh_only_clause_nodup F H L b hF hL hSlots hb'
  exact ⟨hsum, hbound, hlength, hclauses⟩

/-- The odd case has a three-by-three residual profile. The family is a
list/multiset: repeated clauses at different indices are allowed; only the
variables within each clause are required to differ. -/
theorem odd_instance :
    cyclicResidualCounts 3 3 = [3, 3, 3] ∧
    (cyclicResidualCounts 3 3).sum = 9 ∧
    (∀ v, v < 3 → 4 - (cyclicMixedStream 3 3).count v ≤ 3) ∧
    (residualFreshOnlyClauseFamily 3 3 3).length = 3 ∧
    (∀ clause, clause ∈ residualFreshOnlyClauseFamily 3 3 3 →
      clause.length = 3 ∧ clause.Nodup) := by
  have h := solution 3 3 3 (by decide) (by decide) (by decide)
  refine ⟨by decide, ?_, ?_, h.2.2.1, h.2.2.2⟩
  · simpa using h.1
  · exact h.2.1

#print axioms solution
#print axioms odd_instance
