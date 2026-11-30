-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionDataTranslationAtContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:24:17.080131+00:00
-- url     : https://prove2.me/submissions/6b997e8d-d743-4957-b5f2-05d7006b7b7f

import Mathlib
import Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
import Theorems.hex_36.hex_35.Thm_Kyprianou_Ch06_Bridges_leftInverseClockTranslationAtAttainedLevelV2
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The complete canonical mark is invariant under a restart at a maximum
contact with attained clock level. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s u : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s) (hu : 0 < u)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    indexedExcursionDataV2 X L (s+u) w =
      indexedExcursionDataV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-L T z) u w := by
  classical
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-L T z
  let a := excursionInverseClockLeftV2 K u w
  let b := excursionInverseClockV2 K u w
  have ha := Bridges.leftInverseClockTranslationAtAttainedLevelV2 L w T s u hm hT hu
  have hb := Bridges.inverseClockTranslationAtAttainedLevelV2 L w T s u hm hT
  change excursionInverseClockLeftV2 L (s+u) w = (T:WithTop NNReal)+a at ha
  change excursionInverseClockV2 L (s+u) w = (T:WithTop NNReal)+b at hb
  have hmax (r : NNReal) : runningMaximum X (T+r) w =
      X T w + runningMaximum Y r w :=
    Bridges.runningMaximumTranslationAtContactV2 X w T hB hX r
  let life (a b : WithTop NNReal) : WithTop NNReal :=
    if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0:NNReal):WithTop NNReal)
  let path (Z : NNReal → Omega → Real) (a b : WithTop NNReal) (q : NNReal) : Real :=
    if life a b ≠ ⊤ ∧ (life a b).untopD 0 ≤ q then
      runningMaximum Z (b.untopD 0) w-runningMaximum Z (a.untopD 0) w
    else Z (a.untopD 0+q) w-runningMaximum Z (a.untopD 0) w
  let mk (f : NNReal → Real) (ell : WithTop NNReal) : Option ExcursionMarkDataV2 :=
    some (f,ell,⨆ q : {q : NNReal // 0 < q ∧ (q:WithTop NNReal) < ell},
      ENNReal.ofReal (-f q.1),if ell = ⊤ then none else some (f (ell.untopD 0)).toNNReal)
  change (if excursionInverseClockLeftV2 L (s+u) w < excursionInverseClockV2 L (s+u) w then
      mk (path X (excursionInverseClockLeftV2 L (s+u) w) (excursionInverseClockV2 L (s+u) w))
        (life (excursionInverseClockLeftV2 L (s+u) w) (excursionInverseClockV2 L (s+u) w)) else none) =
    (if a < b then mk (path Y a b) (life a b) else none)
  rw [ha,hb]
  have hiff := WithTop.add_lt_add_iff_left (x:=(T:WithTop NNReal)) (y:=a) (z:=b) WithTop.coe_ne_top
  by_cases hab : a < b
  · rw [if_pos (hiff.mpr hab),if_pos hab]
    have haf : a ≠ ⊤ := ne_top_of_lt hab
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp haf
    have hsA : (((T:WithTop NNReal)+a).untopD 0 : NNReal) = T+v := by
      rw [← hv,← WithTop.coe_add,WithTop.untopD_coe]
    have hsB : (a.untopD 0 : NNReal) = v := by rw [← hv,WithTop.untopD_coe]
    have hbt : (T:WithTop NNReal)+b = ⊤ ↔ b = ⊤ :=
      WithTop.coe_add_eq_top_iff
    have hl : life ((T:WithTop NNReal)+a) ((T:WithTop NNReal)+b) = life a b := by
      dsimp only [life]
      by_cases h : b = ⊤
      · rw [if_pos (hbt.mpr h),if_pos h]
      · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp h
        have hrT : (((T:WithTop NNReal)+b).untopD 0 : NNReal) = T+r := by
          rw [← hr,← WithTop.coe_add,WithTop.untopD_coe]
        have hrB : (b.untopD 0 : NNReal) = r := by rw [← hr,WithTop.untopD_coe]
        rw [if_neg (fun hh => h (hbt.mp hh)),if_neg h,hrT,hrB,hsA,hsB]
        congr 1
        rw [add_comm T r,add_comm T v,add_tsub_add_eq_tsub_right]
    have hp : path X ((T:WithTop NNReal)+a) ((T:WithTop NNReal)+b) = path Y a b := by
      funext q
      dsimp only [path]
      rw [hl,hsA,hsB,hmax v]
      by_cases h : life a b ≠ ⊤ ∧ (life a b).untopD 0 ≤ q
      · rw [if_pos h,if_pos h]
        have hn : b ≠ ⊤ := by
          intro hh
          exact h.1 (by simp only [life,hh,if_pos])
        obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
        have hrT : (((T:WithTop NNReal)+b).untopD 0 : NNReal) = T+r := by
          rw [← hr,← WithTop.coe_add,WithTop.untopD_coe]
        have hrB : (b.untopD 0 : NNReal) = r := by rw [← hr,WithTop.untopD_coe]
        rw [hrT,hrB,hmax r]
        ring
      · rw [if_neg h,if_neg h]
        dsimp [Y]
        rw [add_assoc]
        ring
    rw [hl,hp]
  · rw [if_neg (fun h => hab (hiff.mp h)),if_neg hab]
