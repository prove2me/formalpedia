-- Prove2me | solution 1 for syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:53:41.142366+00:00
-- url     : https://prove2.me/submissions/aaea3f00-95a1-4336-82e2-68220b638353

import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false

private theorem constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, List.length_append, List.sum_cons, syracuseAffineConstant, pow_add]
    rw [ih]
    ring

private structure AffineResidue where
  ternary : ℕ
  dyadic : ℕ
  constant : ℕ
  deriving DecidableEq

private def residue (M : ℕ) (w : List ℕ) : AffineResidue :=
  ⟨3 ^ w.length % M, 2 ^ w.sum % M, syracuseAffineConstant w % M⟩

private def concatResidues (M : ℕ) (u v : AffineResidue) : AffineResidue :=
  ⟨(u.ternary * v.ternary) % M, (u.dyadic * v.dyadic) % M,
    (v.ternary * u.constant + u.dyadic * v.constant) % M⟩

private theorem concat_is_append (M : ℕ) (u v : List ℕ) :
    concatResidues M (residue M u) (residue M v) = residue M (u ++ v) := by
  simp only [concatResidues, residue, List.length_append, List.sum_append, constant_append, pow_add]
  congr 1
  · simp
  · simp
  · rw [Nat.add_mod _ _ M, Nat.add_mod (3^v.length * syracuseAffineConstant u) _ M]
    simp

private def mechanicalLetter (p K i : ℕ) : ℕ :=
  (i + 1) * K / p - i * K / p

private def wordSlice (p K lo len : ℕ) : List ℕ :=
  (List.range' lo len).map (mechanicalLetter p K)

/-- Compute the three affine residues by a balanced scan, instead of
constructing the long valuation list or its large affine constant. -/
private def scan (M p K : ℕ) : ℕ → ℕ → ℕ → AffineResidue
  | 0, lo, len =>
    if len = 0 then ⟨1 % M, 1 % M, 0⟩
    else ⟨3 % M, 2 ^ mechanicalLetter p K lo % M, 1 % M⟩
  | fuel + 1, lo, len =>
    let left := len / 2
    concatResidues M (scan M p K fuel lo left)
      (scan M p K fuel (lo + left) (len - left))

private theorem slice_append (p K lo a b : ℕ) :
    wordSlice p K lo a ++ wordSlice p K (lo + a) b = wordSlice p K lo (a + b) := by
  unfold wordSlice
  rw [← List.map_append, List.range'_append_1]

private theorem scan_correct (M p K fuel lo len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    scan M p K fuel lo len = residue M (wordSlice p K lo len) := by
  induction fuel generalizing lo len with
  | zero =>
    simp only [pow_zero] at hlen
    obtain rfl | rfl : len = 0 ∨ len = 1 := by omega
    · simp [scan, residue, wordSlice, syracuseAffineConstant]
    · simp [scan, residue, wordSlice, List.range'_succ, syracuseAffineConstant]
  | succ fuel ih =>
    have hlo : len / 2 ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
    have hhi : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
    rw [scan, ih lo _ hlo, ih (lo + len / 2) _ hhi, concat_is_append, slice_append]
    congr 2
    omega

private theorem mechanical_sum (p K lo len : ℕ) :
    (wordSlice p K lo len).sum = (lo + len) * K / p - lo * K / p := by
  induction len generalizing lo with
  | zero => simp [wordSlice]
  | succ len ih =>
    simp only [wordSlice, List.range'_succ, List.map_cons, List.sum_cons]
    change mechanicalLetter p K lo + (wordSlice p K (lo+1) len).sum = _
    rw [ih]
    have h₁ : lo * K / p ≤ (lo+1)*K/p :=
      Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega))
    have h₂ : (lo+1) * K / p ≤ (lo+1+len)*K/p :=
      Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega))
    unfold mechanicalLetter
    rw [show lo + 1 + len = lo + (len + 1) by omega] at *
    omega

private theorem shift_constant (M : ℕ) (u v : List ℕ)
    (hpower : 3 ^ (u ++ v).length ≡ 2 ^ (u ++ v).sum [MOD M]) :
    3 ^ u.length * syracuseAffineConstant (u ++ v) ≡
      2 ^ u.sum * syracuseAffineConstant (v ++ u) [MOD M] := by
  have hp : 3 ^ u.length * 3 ^ v.length ≡ 2 ^ u.sum * 2 ^ v.sum [MOD M] := by
    simpa only [List.length_append, List.sum_append, pow_add] using hpower
  apply Nat.ModEq.add_right_cancel (hp.mul_right (syracuseAffineConstant u)).symm
  have algebra :
      3 ^ u.length * syracuseAffineConstant (u ++ v) +
        (2 ^ u.sum * 2 ^ v.sum) * syracuseAffineConstant u =
        2 ^ u.sum * syracuseAffineConstant (v ++ u) +
          (3 ^ u.length * 3 ^ v.length) * syracuseAffineConstant u := by
    rw [constant_append, constant_append]
    ring
  rw [algebra]

private theorem rotations_preserve_nonzero (M d : ℕ) (w : List ℕ)
    (hcop : Nat.Coprime M 3)
    (hpower : 3 ^ w.length ≡ 2 ^ w.sum [MOD M])
    (hconst : ¬ M ∣ syracuseAffineConstant w) :
    ¬ M ∣ syracuseAffineConstant (w.rotate d) := by
  intro bad
  let u := w.take (d % w.length)
  let v := w.drop (d % w.length)
  have huv : u ++ v = w := List.take_append_drop _ _
  have hvu : v ++ u = w.rotate d := List.rotate_eq_drop_append_take_mod.symm
  have hshift := shift_constant M u v (by simpa only [huv] using hpower)
  rw [hvu, huv] at hshift
  apply hconst
  apply (hcop.pow_right u.length).dvd_of_dvd_mul_left
  exact Nat.modEq_zero_iff_dvd.mp
    (hshift.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right bad _)))

private theorem append_checked (M p K lo a b : ℕ) (x y : AffineResidue)
    (h₁ : residue M (wordSlice p K lo a) = x)
    (h₂ : residue M (wordSlice p K (lo + a) b) = y) :
    residue M (wordSlice p K lo (a + b)) = concatResidues M x y := by
  have h := concat_is_append M (wordSlice p K lo a) (wordSlice p K (lo + a) b)
  rw [slice_append, h₁, h₂] at h
  exact h.symm

private abbrev P : ℕ := 190537
private abbrev K : ℕ := 301994
private abbrev M : ℕ := 11190050737
private abbrev C₀ : ℕ := 2296226900
private abbrev invThree : ℕ := 7460033825
private abbrev letter (i : ℕ) : ℕ := mechanicalLetter P K i
private abbrev mechSegment (lo len : ℕ) : List ℕ := wordSlice P K lo len
private def base : List ℕ := mechSegment 0 P

private theorem exp_step (i : ℕ) : i * K / P + letter i = (i + 1) * K / P := by
  have h : i * K / P ≤ (i + 1) * K / P :=
    Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega))
  change i * K / P + ((i + 1) * K / P - i * K / P) = _
  omega

private def scanTerm (i : ℕ) : ℕ :=
  (3 ^ (P - 1 - i) * 2 ^ (i * K / P)) % M

private theorem scanTerm_spec' (i : ℕ) (hi : i < P - 1) :
    scanTerm i * invThree ≡ 3 ^ (P - 2 - i) * 2 ^ (i * K / P) [MOD M] := by
  have hinv : 3 * invThree ≡ 1 [MOD M] := by decide
  calc
    scanTerm i * invThree ≡ 3 ^ (P - 1 - i) * 2 ^ (i * K / P) * invThree [MOD M] :=
      (Nat.mod_modEq _ _).mul_right _
    _ = (3 ^ (P - 2 - i) * 2 ^ (i * K / P)) * (3 * invThree) := by
      rw [show P - 1 - i = (P - 2 - i) + 1 by omega, pow_succ]
      ring
    _ ≡ (3 ^ (P - 2 - i) * 2 ^ (i * K / P)) * 1 [MOD M] := hinv.mul_left _
    _ = _ := by rw [Nat.mul_one]

private def advance (i t : ℕ) : ℕ := (t * invThree * 2 ^ (letter i)) % M

private theorem advance_term (i : ℕ) (hi : i < P - 1) :
    advance i (scanTerm i) = scanTerm (i + 1) := by
  have h := (scanTerm_spec' i hi).mul_right (2 ^ letter i)
  change (scanTerm i * invThree * 2 ^ letter i) % M =
    (3 ^ (P - 1 - (i+1)) * 2 ^ ((i+1) * K / P)) % M
  unfold Nat.ModEq at h
  rw [h, show P-1-(i+1) = P-2-i by omega, Nat.mul_assoc, ← pow_add, exp_step]

private def safeSwap (i t : ℕ) : Bool :=
  decide ((3996725448 + ((t * invThree) % M) * 2 ^ letter (i+1)) % M ≠
    (((t * invThree) % M) * 2 ^ letter i) % M)

private structure BlockResult where
  next : ℕ
  ok : Bool
  deriving DecidableEq

private def walk : ℕ → ℕ → ℕ → ℕ → BlockResult
  | 0, lo, len, t =>
    if len = 0 then ⟨t, true⟩ else ⟨advance lo t, safeSwap lo t⟩
  | fuel+1, lo, len, t =>
    let left := len / 2
    let resultL := walk fuel lo left t
    let resultR := walk fuel (lo + left) (len - left) resultL.next
    ⟨resultR.next, resultL.ok && resultR.ok⟩

private def SafeRange (lo len : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + len → safeSwap i (scanTerm i) = true

private theorem range_join (lo a b : ℕ)
    (ha : SafeRange lo a) (hb : SafeRange (lo + a) b) : SafeRange lo (a + b) := by
  intro i hlo hi
  by_cases hx : i < lo + a
  · exact ha i hlo hx
  · exact hb i (by omega) (by omega)

private theorem walk_correct (fuel lo len : ℕ) (hlen : len ≤ 2 ^ fuel)
    (hbound : lo + len ≤ P - 1) :
    (walk fuel lo len (scanTerm lo)).next = scanTerm (lo + len) ∧
    ((walk fuel lo len (scanTerm lo)).ok = true → SafeRange lo len) := by
  induction fuel generalizing lo len with
  | zero =>
    simp only [pow_zero] at hlen
    obtain rfl | rfl : len = 0 ∨ len = 1 := by omega
    · simp [walk, SafeRange] <;> omega
    · have hlo : lo < P - 1 := by omega
      simp only [walk, Nat.one_ne_zero, ↓reduceIte]
      refine ⟨advance_term lo hlo, fun h i hl hh => ?_⟩
      have he : i = lo := by omega
      simpa only [he] using h
  | succ fuel ih =>
    have h₁ : len/2 ≤ 2^fuel := by rw [pow_succ] at hlen; omega
    have h₂ : len-len/2 ≤ 2^fuel := by rw [pow_succ] at hlen; omega
    have a := ih lo (len/2) h₁ (by omega)
    have b := ih (lo+len/2) (len-len/2) h₂ (by omega)
    have joined : len/2+(len-len/2) = len := by omega
    simp only [walk, a.1, Bool.and_eq_true]
    constructor
    · rw [b.1]; congr 1; omega
    · intro h
      rw [← joined]
      exact range_join _ _ _ (a.2 h.1) (b.2 h.2)

private theorem certified_block (fuel lo len initial final : ℕ)
    (hlen : len ≤ 2^fuel) (hbound : lo+len ≤ P-1)
    (hinit : scanTerm lo = initial)
    (hcalc : walk fuel lo len initial = ⟨final,true⟩) :
    scanTerm (lo+len) = final ∧ SafeRange lo len := by
  have h := walk_correct fuel lo len hlen hbound
  rw [hinit, hcalc] at h
  exact ⟨h.1.symm, h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem core_residue : residue M (mechSegment 1 (P-2)) = ⟨850249274,9349068486,4301257509⟩ := by
  have c0 : scan M P K 13 1 8192 = ⟨5725379381, 1167491309, 5349010779⟩ := by
    decide +kernel
  have part0 := (scan_correct M P K 13 1 8192 (by decide)).symm.trans c0
  have c1 : scan M P K 13 8193 8192 = ⟨5725379381, 1167491309, 1142324999⟩ := by
    decide +kernel
  have part1 := (scan_correct M P K 13 8193 8192 (by decide)).symm.trans c1
  have c2 : scan M P K 13 16385 8192 = ⟨5725379381, 1167491309, 6231988351⟩ := by
    decide +kernel
  have part2 := (scan_correct M P K 13 16385 8192 (by decide)).symm.trans c2
  have c3 : scan M P K 13 24577 8192 = ⟨5725379381, 1167491309, 6930479956⟩ := by
    decide +kernel
  have part3 := (scan_correct M P K 13 24577 8192 (by decide)).symm.trans c3
  have c4 : scan M P K 13 32769 8192 = ⟨5725379381, 1167491309, 11139265358⟩ := by
    decide +kernel
  have part4 := (scan_correct M P K 13 32769 8192 (by decide)).symm.trans c4
  have c5 : scan M P K 13 40961 8192 = ⟨5725379381, 1167491309, 10223016701⟩ := by
    decide +kernel
  have part5 := (scan_correct M P K 13 40961 8192 (by decide)).symm.trans c5
  have c6 : scan M P K 13 49153 8192 = ⟨5725379381, 1167491309, 7309710372⟩ := by
    decide +kernel
  have part6 := (scan_correct M P K 13 49153 8192 (by decide)).symm.trans c6
  have c7 : scan M P K 13 57345 8192 = ⟨5725379381, 1167491309, 7796648488⟩ := by
    decide +kernel
  have part7 := (scan_correct M P K 13 57345 8192 (by decide)).symm.trans c7
  have c8 : scan M P K 13 65537 8192 = ⟨5725379381, 1167491309, 4528573900⟩ := by
    decide +kernel
  have part8 := (scan_correct M P K 13 65537 8192 (by decide)).symm.trans c8
  have c9 : scan M P K 13 73729 8192 = ⟨5725379381, 1167491309, 10538429092⟩ := by
    decide +kernel
  have part9 := (scan_correct M P K 13 73729 8192 (by decide)).symm.trans c9
  have c10 : scan M P K 13 81921 8192 = ⟨5725379381, 1167491309, 11128116141⟩ := by
    decide +kernel
  have part10 := (scan_correct M P K 13 81921 8192 (by decide)).symm.trans c10
  have c11 : scan M P K 13 90113 8192 = ⟨5725379381, 1167491309, 9276037946⟩ := by
    decide +kernel
  have part11 := (scan_correct M P K 13 90113 8192 (by decide)).symm.trans c11
  have c12 : scan M P K 13 98305 8192 = ⟨5725379381, 1167491309, 4749944749⟩ := by
    decide +kernel
  have part12 := (scan_correct M P K 13 98305 8192 (by decide)).symm.trans c12
  have c13 : scan M P K 13 106497 8192 = ⟨5725379381, 1167491309, 1403616854⟩ := by
    decide +kernel
  have part13 := (scan_correct M P K 13 106497 8192 (by decide)).symm.trans c13
  have c14 : scan M P K 13 114689 8192 = ⟨5725379381, 1167491309, 2070752369⟩ := by
    decide +kernel
  have part14 := (scan_correct M P K 13 114689 8192 (by decide)).symm.trans c14
  have c15 : scan M P K 13 122881 8192 = ⟨5725379381, 1167491309, 10148748318⟩ := by
    decide +kernel
  have part15 := (scan_correct M P K 13 122881 8192 (by decide)).symm.trans c15
  have c16 : scan M P K 13 131073 8192 = ⟨5725379381, 1167491309, 1672653380⟩ := by
    decide +kernel
  have part16 := (scan_correct M P K 13 131073 8192 (by decide)).symm.trans c16
  have c17 : scan M P K 13 139265 8192 = ⟨5725379381, 1167491309, 7974187440⟩ := by
    decide +kernel
  have part17 := (scan_correct M P K 13 139265 8192 (by decide)).symm.trans c17
  have c18 : scan M P K 13 147457 8192 = ⟨5725379381, 1167491309, 2019841728⟩ := by
    decide +kernel
  have part18 := (scan_correct M P K 13 147457 8192 (by decide)).symm.trans c18
  have c19 : scan M P K 13 155649 8192 = ⟨5725379381, 1167491309, 2077262619⟩ := by
    decide +kernel
  have part19 := (scan_correct M P K 13 155649 8192 (by decide)).symm.trans c19
  have c20 : scan M P K 13 163841 8192 = ⟨5725379381, 1167491309, 2829754976⟩ := by
    decide +kernel
  have part20 := (scan_correct M P K 13 163841 8192 (by decide)).symm.trans c20
  have c21 : scan M P K 13 172033 8192 = ⟨5725379381, 1167491309, 11132469175⟩ := by
    decide +kernel
  have part21 := (scan_correct M P K 13 172033 8192 (by decide)).symm.trans c21
  have c22 : scan M P K 13 180225 8192 = ⟨5725379381, 1167491309, 7581817114⟩ := by
    decide +kernel
  have part22 := (scan_correct M P K 13 180225 8192 (by decide)).symm.trans c22
  have c23 : scan M P K 12 188417 2119 = ⟨6030911852, 3223114145, 1548185763⟩ := by
    decide +kernel
  have part23 := (scan_correct M P K 12 188417 2119 (by decide)).symm.trans c23
  have joined0_0 := append_checked M P K 1 8192 8192 _ _ part0 part1
  have joined0_1 := append_checked M P K 16385 8192 8192 _ _ part2 part3
  have joined0_2 := append_checked M P K 32769 8192 8192 _ _ part4 part5
  have joined0_3 := append_checked M P K 49153 8192 8192 _ _ part6 part7
  have joined0_4 := append_checked M P K 65537 8192 8192 _ _ part8 part9
  have joined0_5 := append_checked M P K 81921 8192 8192 _ _ part10 part11
  have joined0_6 := append_checked M P K 98305 8192 8192 _ _ part12 part13
  have joined0_7 := append_checked M P K 114689 8192 8192 _ _ part14 part15
  have joined0_8 := append_checked M P K 131073 8192 8192 _ _ part16 part17
  have joined0_9 := append_checked M P K 147457 8192 8192 _ _ part18 part19
  have joined0_10 := append_checked M P K 163841 8192 8192 _ _ part20 part21
  have joined0_11 := append_checked M P K 180225 8192 2119 _ _ part22 part23
  have joined1_0 := append_checked M P K 1 16384 16384 _ _ joined0_0 joined0_1
  have joined1_1 := append_checked M P K 32769 16384 16384 _ _ joined0_2 joined0_3
  have joined1_2 := append_checked M P K 65537 16384 16384 _ _ joined0_4 joined0_5
  have joined1_3 := append_checked M P K 98305 16384 16384 _ _ joined0_6 joined0_7
  have joined1_4 := append_checked M P K 131073 16384 16384 _ _ joined0_8 joined0_9
  have joined1_5 := append_checked M P K 163841 16384 10311 _ _ joined0_10 joined0_11
  have joined2_0 := append_checked M P K 1 32768 32768 _ _ joined1_0 joined1_1
  have joined2_1 := append_checked M P K 65537 32768 32768 _ _ joined1_2 joined1_3
  have joined2_2 := append_checked M P K 131073 32768 26695 _ _ joined1_4 joined1_5
  have joined3_0 := append_checked M P K 1 65536 65536 _ _ joined2_0 joined2_1
  have joined4_0 := append_checked M P K 1 131072 59463 _ _ joined3_0 joined2_2
  exact joined4_0.trans (by decide +kernel)

private theorem wrap_split :
    [letter 0] ++ (mechSegment 1 (P-2) ++ [letter (P-1)]) = base := by
  have e₀ : mechSegment 0 1 = [letter 0] := by simp [wordSlice, List.range'_succ]
  have e₁ : mechSegment (P-1) 1 = [letter (P-1)] := by simp [wordSlice, List.range'_succ]
  rw [← e₀, ← e₁]
  have s₁ : mechSegment 1 (P-2) ++ mechSegment (P-1) 1 = mechSegment 1 (P-1) := by
    have h := slice_append P K 1 (P-2) 1
    simpa only [show 1+(P-2) = P-1 by decide, show P-2+1 = P-1 by decide] using h
  rw [s₁]
  simpa only [base, Nat.zero_add, show 1+(P-1) = P by decide] using slice_append P K 0 1 (P-1)


private theorem base_residue : residue M base = ⟨7652243466,7652243466,C₀⟩ := by
  have h₀ : letter 0 = 1 := by decide
  have h₁ : letter (P-1) = 2 := by decide
  have hs : [1] ++ (mechSegment 1 (P-2) ++ [2]) = base := by
    simpa only [h₀,h₁] using wrap_split
  rw [← hs, ← concat_is_append, ← concat_is_append, core_residue]
  decide


private theorem residue_unit_cancel (m f k x y : ℕ)
    (hfk : f * k ≡ 1 [MOD m]) (hxy : f * x ≡ y [MOD m]) :
    x ≡ k * y [MOD m] := calc
  x ≡ (f * k) * x [MOD m] := by simpa only [Nat.one_mul] using (hfk.mul_right x).symm
  _ = k * (f * x) := by ring
  _ ≡ k * y [MOD m] := hxy.mul_left _

private theorem base_length : base.length = P := by
  simp only [base, wordSlice, List.length_map, List.length_range']

private theorem base_sum : base.sum = K := by
  change (wordSlice P K 0 P).sum = K
  rw [mechanical_sum]
  decide

private theorem power_data (m c b : ℕ) (w : List ℕ)
    (h : residue m w = ⟨b,b,c⟩) : 3^w.length ≡ 2^w.sum [MOD m] :=
  (congrArg AffineResidue.ternary h).trans (congrArg AffineResidue.dyadic h).symm

private theorem constant_data (m t q c : ℕ) (w : List ℕ)
    (h : residue m w = ⟨t,q,c⟩) (hsmall : c % m = c) :
    syracuseAffineConstant w ≡ c [MOD m] := by
  have hc := congrArg AffineResidue.constant h
  change syracuseAffineConstant w % m = c at hc
  exact hc.trans hsmall.symm

private theorem ternary_data (m t q c : ℕ) (w : List ℕ)
    (h : residue m w = ⟨t,q,c⟩) (hsmall : t % m = t) :
    3^w.length ≡ t [MOD m] := by
  have hc := congrArg AffineResidue.ternary h
  change 3^w.length % m = t at hc
  exact hc.trans hsmall.symm

private theorem dyadic_data (m t q c : ℕ) (w : List ℕ)
    (h : residue m w = ⟨t,q,c⟩) (hsmall : q % m = q) :
    2^w.sum ≡ q [MOD m] := by
  have hc := congrArg AffineResidue.dyadic h
  change 2^w.sum % m = q at hc
  exact hc.trans hsmall.symm

private theorem fixed_powers : 3 ^ P ≡ 2 ^ K [MOD M] := by
  have h := power_data M C₀ 7652243466 base base_residue
  rw [base_length, base_sum] at h
  exact h

private theorem base_const : syracuseAffineConstant base ≡ C₀ [MOD M] :=
  constant_data M 7652243466 7652243466 C₀ base base_residue (by decide)

private theorem modulus_denom : M ∣ 2 ^ K - 3 ^ P := fixed_powers.dvd'

private theorem initial_term : scanTerm 0 = 2550747822 := by
  have h := ternary_data M 7652243466 7652243466 C₀ base base_residue (by decide)
  rw [base_length] at h
  have threeMul : 3 * 3 ^ (P-1) ≡ 7652243466 [MOD M] := by
    rw [←pow_succ', show P-1+1 = P by decide]
    exact h
  have reduced := residue_unit_cancel M 3 invThree _ _ (by decide) threeMul
  have hsmall : invThree * 7652243466 ≡ 2550747822 [MOD M] := by decide
  change (3 ^ (P-1-0) * 2 ^ (0*K/P)) % M = _
  rw [Nat.sub_zero, Nat.zero_mul, Nat.zero_div, pow_zero, Nat.mul_one]
  exact reduced.trans hsmall

private theorem split_base_interior (i : ℕ) (hi : i < P - 1) :
    mechSegment 0 i ++ [letter i, letter (i+1)] ++ mechSegment (i+2) (P-(i+2)) = base := by
  have pair : mechSegment i 2 = [letter i, letter (i+1)] := by
    simp [wordSlice, List.range'_succ]
  rw [← pair]
  have h₁ : mechSegment 0 i ++ mechSegment i 2 = mechSegment 0 (i+2) := by
    simpa using slice_append P K 0 i 2
  rw [h₁]
  have h₂ := slice_append P K 0 (i+2) (P-(i+2))
  rw [show i+2+(P-(i+2)) = P by omega] at h₂
  simpa only [base, Nat.zero_add] using h₂


private theorem initial_two : scanTerm 2 = 9727365222 := by
  have h₀ := advance_term 0 (by decide)
  rw [initial_term] at h₀
  have h₁ : scanTerm 1 = 1700498548 := h₀.symm.trans (by decide)
  have h₂ := advance_term 1 (by decide)
  rw [h₁] at h₂
  exact h₂.symm.trans (by decide)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem all_safe_pairs : SafeRange 2 (P-3) := by
  have c0 : walk 13 2 8192 9727365222 = ⟨3416912915, true⟩ := by
    decide +kernel
  have piece0 := certified_block 13 2 8192 9727365222 3416912915 (by decide) (by decide) initial_two c0
  have c1 : walk 13 8194 8192 3416912915 = ⟨6277541541, true⟩ := by
    decide +kernel
  have piece1 := certified_block 13 8194 8192 3416912915 6277541541 (by decide) (by decide) piece0.1 c1
  have c2 : walk 13 16386 8192 6277541541 = ⟨7813533197, true⟩ := by
    decide +kernel
  have piece2 := certified_block 13 16386 8192 6277541541 7813533197 (by decide) (by decide) piece1.1 c2
  have c3 : walk 13 24578 8192 7813533197 = ⟨1654217143, true⟩ := by
    decide +kernel
  have piece3 := certified_block 13 24578 8192 7813533197 1654217143 (by decide) (by decide) piece2.1 c3
  have c4 : walk 13 32770 8192 1654217143 = ⟨3568400216, true⟩ := by
    decide +kernel
  have piece4 := certified_block 13 32770 8192 1654217143 3568400216 (by decide) (by decide) piece3.1 c4
  have c5 : walk 13 40962 8192 3568400216 = ⟨9479546742, true⟩ := by
    decide +kernel
  have piece5 := certified_block 13 40962 8192 3568400216 9479546742 (by decide) (by decide) piece4.1 c5
  have c6 : walk 13 49154 8192 9479546742 = ⟨2518162759, true⟩ := by
    decide +kernel
  have piece6 := certified_block 13 49154 8192 9479546742 2518162759 (by decide) (by decide) piece5.1 c6
  have c7 : walk 13 57346 8192 2518162759 = ⟨2905645656, true⟩ := by
    decide +kernel
  have piece7 := certified_block 13 57346 8192 2518162759 2905645656 (by decide) (by decide) piece6.1 c7
  have c8 : walk 13 65538 8192 2905645656 = ⟨8799275357, true⟩ := by
    decide +kernel
  have piece8 := certified_block 13 65538 8192 2905645656 8799275357 (by decide) (by decide) piece7.1 c8
  have c9 : walk 13 73730 8192 8799275357 = ⟨3580846295, true⟩ := by
    decide +kernel
  have piece9 := certified_block 13 73730 8192 8799275357 3580846295 (by decide) (by decide) piece8.1 c9
  have c10 : walk 13 81922 8192 3580846295 = ⟨11016230650, true⟩ := by
    decide +kernel
  have piece10 := certified_block 13 81922 8192 3580846295 11016230650 (by decide) (by decide) piece9.1 c10
  have c11 : walk 13 90114 8192 11016230650 = ⟨6463461441, true⟩ := by
    decide +kernel
  have piece11 := certified_block 13 90114 8192 11016230650 6463461441 (by decide) (by decide) piece10.1 c11
  have c12 : walk 13 98306 8192 6463461441 = ⟨4362299786, true⟩ := by
    decide +kernel
  have piece12 := certified_block 13 98306 8192 6463461441 4362299786 (by decide) (by decide) piece11.1 c12
  have c13 : walk 13 106498 8192 4362299786 = ⟨7893386842, true⟩ := by
    decide +kernel
  have piece13 := certified_block 13 106498 8192 4362299786 7893386842 (by decide) (by decide) piece12.1 c13
  have c14 : walk 13 114690 8192 7893386842 = ⟨4852206102, true⟩ := by
    decide +kernel
  have piece14 := certified_block 13 114690 8192 7893386842 4852206102 (by decide) (by decide) piece13.1 c14
  have c15 : walk 13 122882 8192 4852206102 = ⟨4936281403, true⟩ := by
    decide +kernel
  have piece15 := certified_block 13 122882 8192 4852206102 4936281403 (by decide) (by decide) piece14.1 c15
  have c16 : walk 13 131074 8192 4936281403 = ⟨8605293124, true⟩ := by
    decide +kernel
  have piece16 := certified_block 13 131074 8192 4936281403 8605293124 (by decide) (by decide) piece15.1 c16
  have c17 : walk 13 139266 8192 8605293124 = ⟨2996044611, true⟩ := by
    decide +kernel
  have piece17 := certified_block 13 139266 8192 8605293124 2996044611 (by decide) (by decide) piece16.1 c17
  have c18 : walk 13 147458 8192 2996044611 = ⟨7666705575, true⟩ := by
    decide +kernel
  have piece18 := certified_block 13 147458 8192 2996044611 7666705575 (by decide) (by decide) piece17.1 c18
  have c19 : walk 13 155650 8192 7666705575 = ⟨4037339458, true⟩ := by
    decide +kernel
  have piece19 := certified_block 13 155650 8192 7666705575 4037339458 (by decide) (by decide) piece18.1 c19
  have c20 : walk 13 163842 8192 4037339458 = ⟨9424365074, true⟩ := by
    decide +kernel
  have piece20 := certified_block 13 163842 8192 4037339458 9424365074 (by decide) (by decide) piece19.1 c20
  have c21 : walk 13 172034 8192 9424365074 = ⟨10006804657, true⟩ := by
    decide +kernel
  have piece21 := certified_block 13 172034 8192 9424365074 10006804657 (by decide) (by decide) piece20.1 c21
  have c22 : walk 13 180226 8192 10006804657 = ⟨2981417076, true⟩ := by
    decide +kernel
  have piece22 := certified_block 13 180226 8192 10006804657 2981417076 (by decide) (by decide) piece21.1 c22
  have c23 : walk 12 188418 2118 2981417076 = ⟨7508086235, true⟩ := by
    decide +kernel
  have piece23 := certified_block 12 188418 2118 2981417076 7508086235 (by decide) (by decide) piece22.1 c23
  have joined0_0 := range_join 2 8192 8192 piece0.2 piece1.2
  have joined0_1 := range_join 16386 8192 8192 piece2.2 piece3.2
  have joined0_2 := range_join 32770 8192 8192 piece4.2 piece5.2
  have joined0_3 := range_join 49154 8192 8192 piece6.2 piece7.2
  have joined0_4 := range_join 65538 8192 8192 piece8.2 piece9.2
  have joined0_5 := range_join 81922 8192 8192 piece10.2 piece11.2
  have joined0_6 := range_join 98306 8192 8192 piece12.2 piece13.2
  have joined0_7 := range_join 114690 8192 8192 piece14.2 piece15.2
  have joined0_8 := range_join 131074 8192 8192 piece16.2 piece17.2
  have joined0_9 := range_join 147458 8192 8192 piece18.2 piece19.2
  have joined0_10 := range_join 163842 8192 8192 piece20.2 piece21.2
  have joined0_11 := range_join 180226 8192 2118 piece22.2 piece23.2
  have joined1_0 := range_join 2 16384 16384 joined0_0 joined0_1
  have joined1_1 := range_join 32770 16384 16384 joined0_2 joined0_3
  have joined1_2 := range_join 65538 16384 16384 joined0_4 joined0_5
  have joined1_3 := range_join 98306 16384 16384 joined0_6 joined0_7
  have joined1_4 := range_join 131074 16384 16384 joined0_8 joined0_9
  have joined1_5 := range_join 163842 16384 10310 joined0_10 joined0_11
  have joined2_0 := range_join 2 32768 32768 joined1_0 joined1_1
  have joined2_1 := range_join 65538 32768 32768 joined1_2 joined1_3
  have joined2_2 := range_join 131074 32768 26694 joined1_4 joined1_5
  have joined3_0 := range_join 2 65536 65536 joined2_0 joined2_1
  have joined4_0 := range_join 2 131072 59462 joined3_0 joined2_2
  exact joined4_0

private theorem two_swap_identity (u m v : List ℕ) (a b c d : ℕ) :
    let left := 3^(m.length+2+v.length) * 2^u.sum
    let right := 3^v.length * 2^(u.sum+a+b+m.sum)
    syracuseAffineConstant (u ++ [b,a] ++ m ++ [d,c] ++ v) + left*2^a + right*2^c =
      syracuseAffineConstant (u ++ [a,b] ++ m ++ [c,d] ++ v) + left*2^b + right*2^d := by
  simp only [constant_append, List.length_append, List.length_cons, List.length_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, syracuseAffineConstant,
    pow_zero, pow_one, pow_add]
  ring

/-- Two disjoint neighboring exchanges change exactly two terms of the
Syracuse affine constant. A single modular check excludes all rotations
of the changed word. The middle segment is allowed to be empty. -/
private theorem exclude_two_of_modular_check (M r : ℕ) (u m v : List ℕ) (a b c d : ℕ)
    (hCoprime : Nat.Coprime M 3)
    (hPowers : 3 ^ (u ++ [a,b] ++ m ++ [c,d] ++ v).length ≡
      2 ^ (u ++ [a,b] ++ m ++ [c,d] ++ v).sum [MOD M])
    (hCheck :
      let left := 3^(m.length+2+v.length) * 2^u.sum
      let right := 3^v.length * 2^(u.sum+a+b+m.sum)
      (syracuseAffineConstant (u ++ [a,b] ++ m ++ [c,d] ++ v) + left*2^b + right*2^d) % M ≠
        (left*2^a + right*2^c) % M) :
    ¬ (2 ^ (u ++ [a,b] ++ m ++ [c,d] ++ v).sum -
        3 ^ (u ++ [a,b] ++ m ++ [c,d] ++ v).length) ∣
      syracuseAffineConstant ((u ++ [b,a] ++ m ++ [d,c] ++ v).rotate r) := by
  let tail := u ++ [b,a] ++ m ++ [d,c] ++ v
  have hlen : tail.length = (u ++ [a,b] ++ m ++ [c,d] ++ v).length := by
    simp only [tail, List.length_append, List.length_cons, List.length_nil]
  have hsum : tail.sum = (u ++ [a,b] ++ m ++ [c,d] ++ v).sum := by
    simp only [tail, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hp : 3 ^ tail.length ≡ 2 ^ tail.sum [MOD M] := by
    rw [hlen, hsum]
    exact hPowers
  have hnonzero : ¬ M ∣ syracuseAffineConstant tail := by
    intro h
    have congr := (Nat.modEq_zero_iff_dvd.mpr h).add_right
      ((3^(m.length+2+v.length) * 2^u.sum)*2^a)
    have congr' := congr.add_right ((3^v.length * 2^(u.sum+a+b+m.sum))*2^c)
    rw [Nat.zero_add, two_swap_identity u m v a b c d] at congr'
    exact hCheck congr'
  exact fun h => rotations_preserve_nonzero M r tail hCoprime hp hnonzero
    (hPowers.dvd'.trans h)

private theorem first_correction_factor : 3^(P-2) ≡ 850249274 [MOD M] := by
  have h := ternary_data M 850249274 9349068486 4301257509
    (mechSegment 1 (P-2)) core_residue (by decide)
  simpa only [wordSlice, List.length_map, List.length_range'] using h

private theorem anchored_check (a b c f g : ℕ)
    (hC : c ≡ C₀ [MOD M])
    (hF : f ≡ 850249274 [MOD M])
    (hG : g ≡ ((scanTerm a * invThree) % M) [MOD M])
    (hc : safeSwap a (scanTerm a) = true)
    (hb : b = letter a) :
    (c + f*4 + g*2^letter (a+1)) % M ≠ (f*2 + g*2^b) % M := by
  intro contra
  have E : (c + f*4 + g*2^letter (a+1)) ≡ (f*2 + g*2^b) [MOD M] := contra
  have shift : c+f*4+g*2^letter (a+1) = f*2 + ((c+f*2)+g*2^letter (a+1)) := by ring
  rw [shift] at E
  have cancelled := Nat.ModEq.add_left_cancel' (f*2) E
  have newOffset : c+f*2 ≡ 3996725448 [MOD M] :=
    (hC.add (hF.mul_right 2)).trans (by decide)
  have left := (newOffset.add (hG.mul_right (2^letter (a+1)))).symm
  have right := hG.mul_right (2^b)
  have bad := (left.trans cancelled).trans right
  rw [hb] at bad
  exact (of_decide_eq_true hc) bad

private theorem anchored_split (i : ℕ) (hiLo : 2 ≤ i) (hiHi : i < P-1) :
    [] ++ [1,2] ++ mechSegment 2 (i-2) ++ [letter i,letter (i+1)] ++
      mechSegment (i+2) (P-(i+2)) = base := by
  have h := slice_append P K 0 2 (i-2)
  rw [show 2+(i-2)=i by omega] at h
  have digits : mechSegment 0 2 = [1,2] := by decide
  have hprefix : [1,2] ++ mechSegment 2 (i-2) = mechSegment 0 i := by
    simpa only [Nat.zero_add, digits] using h
  simpa only [List.nil_append, hprefix] using split_base_interior i hiHi

private theorem exclude_anchored (i r : ℕ) (hiLo : 2 ≤ i) (hiHi : i < P-1) :
    ¬ (2^K - 3^P) ∣ syracuseAffineConstant
      (([2,1] ++ mechSegment 2 (i-2) ++ [letter (i+1), letter i] ++
        mechSegment (i+2) (P-(i+2))).rotate r) := by
  let u := mechSegment 2 (i-2)
  let v := mechSegment (i+2) (P-(i+2))
  have base_split : [] ++ [1,2] ++ u ++ [letter i, letter (i+1)] ++ v = base :=
    anchored_split i hiLo hiHi
  have hPowers : 3 ^ ([] ++ [1,2] ++ u ++ [letter i, letter (i+1)] ++ v).length ≡
      2 ^ ([] ++ [1,2] ++ u ++ [letter i, letter (i+1)] ++ v).sum [MOD M] := by
    rw [base_split, base_length, base_sum]
    exact fixed_powers
  have uf : u.length = i-2 := by simp only [u, wordSlice, List.length_map, List.length_range']
  have vf : v.length = P-2-i := by
    simp only [v, wordSlice, List.length_map, List.length_range']
    omega
  have hf : 3 ^ (u.length + 2 + v.length) ≡ 850249274 [MOD M] := by
    rw [uf, vf, show i-2+2+(P-2-i) = P-2 by omega]
    exact first_correction_factor
  have hUsum : 3 + u.sum = i*K/P := by
    change 3 + (mechSegment 2 (i-2)).sum = _
    rw [mechanical_sum, show 2+(i-2)=i by omega, show 2*K/P=3 by decide]
    have monotone : 2*K/P ≤ i*K/P := Nat.div_le_div_right (Nat.mul_le_mul_right K hiLo)
    exact Nat.add_sub_of_le ((by decide : 3 = 2*K/P).le.trans monotone)
  have hg : 3 ^ v.length * 2 ^ (3 + u.sum) ≡ (scanTerm i * invThree) % M [MOD M] := by
    rw [vf, hUsum]
    exact (scanTerm_spec' i hiHi).symm.trans (Nat.mod_modEq _ _).symm
  have hCheck := anchored_check i (letter i) (syracuseAffineConstant base)
    (3^(u.length+2+v.length)) (3^v.length * 2^(3+u.sum)) base_const hf hg
    (all_safe_pairs i hiLo (by omega)) rfl
  have hStep :=
    exclude_two_of_modular_check M r [] u v 1 2 (letter i) (letter (i+1))
      (by decide) hPowers (by
        dsimp only
        rw [base_split]
        simpa only [List.sum_nil, Nat.zero_add, pow_zero, pow_one, Nat.mul_one,
          show (2:ℕ)^2 = 4 by decide, show 1+2=3 by decide] using hCheck)
  rw [base_split, base_length, base_sum] at hStep
  simpa only [List.nil_append] using hStep

/-- The anchored double-exchange family at the first Farey pair is
affinely nondivisible, including all its cyclic rotations. -/
theorem solution (i r : ℕ) (hiLo : 2 ≤ i) (hiHi : i < 190536) :
    let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
    let w := [2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1), e i] ++
      (List.range' (i+2) (190537-(i+2))).map e
    ¬ (2^(301994 : ℕ)-3^(190537 : ℕ)) ∣ syracuseAffineConstant (w.rotate r) := by
  dsimp only
  have e : mechanicalLetter 190537 301994 =
      (fun j : ℕ => (j+1)*301994/190537 - j*301994/190537) := rfl
  simpa only [mechSegment, wordSlice, letter, P, K, e] using exclude_anchored i r hiLo hiHi
