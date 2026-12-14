-- Prove2me | solution 1 for DynApproxIdx.Main.native_separated_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:54:21.729542+00:00
-- url     : https://prove2.me/submissions/11ea701c-c916-4fa4-b73c-ddf00e0e5f41

import Definitions.hex_09.hex_be.Def_DynApproxIdx_Main_NativeSeparatedWindow
import Theorems.hex_61.hex_c2.Thm_DynApproxIdx_Main_native_fallback_window_capacity

open DynApproxIdx.Main DynApproxIdx.Main.NativeSeparatedWindow
open DynApproxIdx.Main.NativeFallbackWindowCapacity
open NativeEnterRejectedMode (width middle descriptor pattern snapshot scratch)
open NativeFallbackImage (growth editCost queryCost nameBound spliceBound depthBound)
open NativeRejectedHardQuery (gateTime commitTime)
open FixedScaleDispatch (overhead)
open FixedScaleController (levels rounds arenaSize firstSource)
open RangeTree.RAM (cap)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
private theorem layout (b s sc : ℕ) (large : threshold b ≤ s) (hsc : s ≤ sc) :
    Layout b s sc ∧ scratch (arena (s^2)) (inverse (s^2))+28 < cap sc := by
  let B:=b+16
  have Bmin : 16 ≤ B := by unfold B;omega
  change 512*B^2 ≤ s at large
  have hs : 256 ≤ s := by have := Nat.pow_le_pow_left Bmin 2;omega
  have slog : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have bs : 256 ≤ B*s := hs.trans (Nat.le_mul_of_pos_left _ (by omega))
  have small : arenaSize b 1 s ≤ 122*B*s^2 := by
    change (256+60*B*s)*(s+3)^1 ≤ _
    rw [pow_one]
    calc
      _ ≤ (61*B*s)*(2*s) := Nat.mul_le_mul (by linarith only [bs]) (by omega)
      _ = _ := by ring
  have front : firstSource b s ≤ arenaSize b 1 s := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    unfold firstSource FixedScaleController.directory levels rounds
    unfold B at *
    linarith only [Nat.mul_le_mul_left (b+16) slog,Nat.zero_le ((b+16)*s)]
  have cut : s^8 < cap sc :=
    Nat.pow_lt_pow_left (by omega : s < sc+3) (by decide)
  have tail : scratch (arena (s^2)) (inverse (s^2))+28 < cap sc := by
    apply lt_of_le_of_lt _ cut
    have big := Nat.pow_le_pow_left hs 4
    have sq := Nat.mul_le_mul_right (s^4) big
    unfold scratch inverse arena
    linarith only [big,sq]
  have span : initialTop (s^2) < cap sc := by
    apply lt_of_le_of_lt _ tail
    unfold scratch inverse arena initialTop
    omega
  refine ⟨⟨by unfold levels rounds;have := Nat.clog_pos (b := 2) (by decide) (by omega : 2 ≤ s);positivity,
    front,?_,span,?_,by apply lt_of_le_of_lt _ span;unfold initialTop;have := Nat.le_self_pow (by decide : 2 ≠ 0) (s^2);omega⟩,tail⟩
  · have height : 113 + 2*levels b s ≤ 13*B*s := by
      unfold levels rounds
      change 113+2*(2*(3*(B*Nat.clog 2 s))) ≤ _
      linarith only [bs,Nat.mul_le_mul_left B slog]
    have range := Nat.mul_le_mul height small
    have raw := Nat.mul_le_mul_right (s^3) large
    have hpos : 1 ≤ s^4 := Nat.one_le_pow _ _ (by omega)
    unfold FixedScaleQueryArena.limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start initialTop
    linarith only [range,raw,hpos]
  · have big := Nat.pow_le_pow_left large 2
    have enough : (122*B)^3 ≤ s^2 := by
      linarith only [big,Nat.mul_le_mul_right (B^3) Bmin,Nat.zero_le (B^3)]
    apply lt_of_le_of_lt _ cut
    refine (Nat.pow_le_pow_left small 3).trans ?_
    rw [mul_pow,←pow_mul]
    exact (Nat.mul_le_mul_right _ enough).trans_eq (by ring)
private theorem logBounds (s M : ℕ) (small : 2 ≤ s) (bound : M ≤ 5*s) :
    nameBound (arena s) ≤ 16 + 2 * Nat.log 2 s ∧ spliceBound M ≤ 5 + Nat.log 2 s := by
  let j := Nat.log 2 s
  have hs : s < 2 * 2^j := by simpa [pow_succ', j] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  constructor
  · have h : arena s + 2 < 2^(16 + 2*j) := by
      rw [pow_add, Nat.mul_comm 2 j, pow_mul]
      have sq := Nat.pow_le_pow_left (show s+1 ≤ 2*2^j from hs) 2
      norm_num [arena]
      nlinarith only [sq, Nat.zero_le s]
    exact Nat.log_lt_of_lt_pow (by omega) h
  · have h : M+2 < 2^(5+j) := by
      rw [pow_add]
      norm_num
      omega
    exact Nat.log_lt_of_lt_pow (by omega) h

private theorem coarseGrowth (j : ℕ) (hj : 1 ≤ j) :
    1120*(16+2*j)^2+13+1100*(5+j)^2+18 ≤ 210000*2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih, Nat.zero_le j, Nat.zero_le (j^2)]

private theorem cursorRoom (s M N : ℕ) (small : 2 ≤ s) (count : N ≤ 4*s)
    (names : nameBound (arena s) ≤ 16 + 2 * Nat.log 2 s)
    (splice : spliceBound M ≤ 5 + Nat.log 2 s) :
    ∀ n top, n ≤ N → top ≤ initialTop s + n * perEdit s M →
      top + (N-n) * perEdit s M ≤ width (arena s) := by
  have linear : perEdit s M ≤ 210000*s := calc
    _ ≤ 1120*(16+2*Nat.log 2 s)^2+13+1100*(5+Nat.log 2 s)^2+18 := by
      unfold perEdit growth
      gcongr
    _ ≤ 210000*2^Nat.log 2 s := coarseGrowth _ (Nat.log_pos (by decide) small)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  intro n top within allotted
  calc
    _ ≤ initialTop s + n * perEdit s M + (N-n) * perEdit s M := Nat.add_le_add_right allotted _
    _ = initialTop s + N * perEdit s M := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le within]
    _ ≤ initialTop s + 4*s * (210000*s) := Nat.add_le_add_left (Nat.mul_le_mul count linear) _
    _ ≤ width (arena s) := by
      unfold initialTop width arena
      ring_nf
      omega


private theorem roomSquared {s sc M N : ℕ} (h : Room s sc M N)
    (tail : scratch (arena (s^2)) (inverse (s^2))+28 < cap sc) :
    Room (s^2) sc M N := by
  have sq : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have small := h.scale.trans sq
  have count : N ≤ 4*s^2 := h.count.trans (by omega)
  have bound : M ≤ 5*s^2 := h.bound.trans (by omega)
  have again : s^2 ≤ (s^2)^2 := Nat.le_self_pow (by decide) _
  have size : 256 ≤ arena (s^2) := by unfold arena;omega
  have names : N+9 ≤ arena (s^2) := by unfold arena;omega
  have windows : M ≤ arena (s^2) := by unfold arena;omega
  obtain ⟨nameLog,spliceLog⟩:=logBounds _ _ small bound
  exact {
    scale := small
    bound := bound
    count := count
    size := size
    cursor := by unfold initialTop; omega
    names := names
    windows := windows
    widthEnd := by unfold width middle; omega
    middleEnd := by unfold middle descriptor; omega
    descriptorEnd := by unfold descriptor inverse; omega
    inverseEnd := by unfold pattern; omega
    patternEnd := by unfold pattern snapshot; omega
    snapshotEnd := by unfold snapshot scratch; omega
    scratchEnd := tail
    radix := h.radix
    remaining := cursorRoom (s^2) M _ small count nameLog spliceLog
    nameLog := nameLog
    spliceLog := spliceLog
    dispatch := le_max_left _ _
    edit := (le_max_left _ _).trans (le_max_right _ _)
    query := (le_max_right _ _).trans (le_max_right _ _)
  }
private def factor (dispatch gate commit a b c : ℕ) :=
  max dispatch (max (gate+a*644543+1+commit) (gate+b*33+c*282+136+commit)) + 1610191

private theorem account (dispatch gate commit a b c s M N J r p d : ℕ)
    (hs : 2 ≤ s) (hJ : 1 ≤ J) (hM : M ≤ 5*s) (hN : N ≤ 4*s)
    (hr : r ≤ 18*J) (hp : p ≤ 6*J) (hd : d ≤ 12*J) :
    let E := 1120*r^2 + 13 + 1100*p^2 + 18
    let edit := gate + (a*(1800*r^2+30+(4*d+30)+35+1700*p^2)+1+commit)
    let query := gate + (b*(4*M+13)+c*((4*d+8)*M+2)+136) + commit
    let C := max dispatch (max edit query)
    let D := factor dispatch gate commit a b c
    edit ≤ D*J^2 ∧ 129 + N*E + 2*M + 8 + C ≤ D*s*J^2 := by
  intro E edit query C D
  have pos : 1 ≤ J^2 := Nat.one_le_pow _ _ hJ
  have lin : J ≤ J^2 := Nat.le_self_pow (by decide) _
  have nSq := Nat.pow_le_pow_left hr 2
  have pSq := Nat.pow_le_pow_left hp 2
  have growthBound : E ≤ 402511*J^2 := by
    unfold E
    linarith only [pos, nSq, pSq]
  have work : 1800*r^2+30+(4*d+30)+35+1700*p^2 ≤ 644543*J^2 := by
    linarith only [pos, lin, nSq, pSq, hd]
  have scaled := fun (t : ℕ) => Nat.le_mul_of_pos_right t pos
  have editBound : edit ≤ (gate+a*644543+1+commit)*J^2 := by
    unfold edit
    linarith only [scaled gate, scaled commit, pos, Nat.mul_le_mul_left a work]
  have sBound : s ≤ s*J^2 := scaled s
  have area : 1 ≤ s*J^2 := by omega
  have ingress : 4*M+13 ≤ 33*(s*J^2) := by omega
  have snapshot : (4*d+8)*M+2 ≤ 282*(s*J^2) := by
    have h : 4*d+8 ≤ 56*J^2 := by omega
    linarith only [Nat.mul_le_mul h hM, area]
  have scaledArea := fun (t : ℕ) => Nat.le_mul_of_pos_right t area
  have queryBound : query ≤ (gate+b*33+c*282+136+commit)*(s*J^2) := by
    unfold query
    linarith only [scaledArea gate, scaledArea commit, area, Nat.mul_le_mul_left b ingress,
      Nat.mul_le_mul_left c snapshot]
  let P := max dispatch (max (gate+a*644543+1+commit) (gate+b*33+c*282+136+commit))
  have eP : gate+a*644543+1+commit ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have peakBound : C ≤ P*(s*J^2) := by
    refine max_le ((scaledArea dispatch).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (max_le (editBound.trans (Nat.mul_le_mul eP (Nat.le_mul_of_pos_left _ (by omega))))
        (queryBound.trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))))
  change edit ≤ (P+1610191)*J^2 ∧ _ ≤ (P+1610191)*s*J^2
  refine ⟨editBound.trans (Nat.mul_le_mul_right _ (eP.trans (Nat.le_add_right _ _))), ?_⟩
  linarith only [Nat.mul_le_mul hN growthBound, hM, sBound, area, peakBound]

private def rawConstant := factor overhead gateTime commitTime
  (NativeRunRejectedEdit.program.emit.size+2)
  ((NativeFallbackQueryInput.program NativeFallbackEditFrame.base).emit.size+2)
  (NativeRawSnapshot.program.emit.size+2)


private theorem logSquare (s : ℕ) (hs : 2 ≤ s) :
    Nat.log 2 (s^2) ≤ 3 * Nat.log 2 s := by
  let j := Nat.log 2 s
  have hj : 1 ≤ j := Nat.log_pos (by decide) hs
  have hs' : s < 2 ^ (j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h : s^2 < 2^(3*j+1) := by
    refine (Nat.pow_lt_pow_left hs' (by decide : 2 ≠ 0)).trans_le ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) h)

theorem solution : NativeSeparatedWindow.Spec := by
  have pos : 0 < (rawConstant : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold rawConstant factor
    exact Nat.add_pos_right _ (by decide)
  refine ⟨(rawConstant : ℝ)*9,by positivity,?_⟩
  intro k s b σ hk seq large sc M L N
  obtain ⟨geo,tail⟩:=layout b s sc large (by unfold sc;omega)
  have h : Room s sc M N:=native_fallback_window_capacity k s σ hk seq
  have h' := roomSquared h tail
  refine ⟨geo,h',?_⟩
  let J := 3 * Nat.log 2 s
  have log := logSquare s h.scale
  have hJ : 1 ≤ J := by have := Nat.log_pos (by decide : 1 < 2) h.scale;unfold J;omega
  have names : nameBound (arena (s^2)) ≤ 18*J := h'.nameLog.trans (by unfold J at *; omega)
  have splice : spliceBound M ≤ 6*J := h.spliceLog.trans (by unfold J at *; omega)
  have depth : depthBound M ≤ 12*J := by
    have mono : Nat.log 2 (M+1) ≤ Nat.log 2 (M+2) := Nat.log_mono_right (by omega)
    unfold depthBound
    unfold spliceBound at splice
    omega
  have natBounds : editCost (arena (s^2)) M ≤ rawConstant*J^2 ∧
      129+N*perEdit (s^2) M+2*M+8+peak (s^2) M ≤ rawConstant*s*J^2 :=
    account overhead gateTime commitTime (NativeRunRejectedEdit.program.emit.size+2)
      ((NativeFallbackQueryInput.program NativeFallbackEditFrame.base).emit.size+2)
      (NativeRawSnapshot.program.emit.size+2) s M N J _ _ _ h.scale hJ h.bound h.count names splice depth

  have logLe : (J : ℝ) ≤ 3*L := by
    unfold J L
    rw [Nat.cast_mul]
    norm_num
    exact Real.natLog_le_logb s 2
  have sqLe := pow_le_pow_left₀ (Nat.cast_nonneg J) logLe 2
  constructor
  · refine (Nat.cast_le.mpr natBounds.1).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left sqLe pos.le).trans_eq (by ring)
  · refine (Nat.cast_le.mpr natBounds.2).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left sqLe (mul_nonneg pos.le (Nat.cast_nonneg s))).trans_eq (by ring)
