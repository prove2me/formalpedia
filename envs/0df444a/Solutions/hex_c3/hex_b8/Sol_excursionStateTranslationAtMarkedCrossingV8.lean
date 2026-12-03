-- Prove2me | solution 1 for excursionStateTranslationAtMarkedCrossingV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:22:57.543675+00:00
-- url     : https://prove2.me/submissions/75ae83f2-b56a-4aac-96a4-ef6d4404f49b

import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Strict inverse times translate when the cut is below the clock at the restart and no earlier time has crossed the cut. -/
private theorem rightInverseClockTranslationAcrossJumpV8 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) :
    excursionInverseClockV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockV2
        (fun t z => L (T+t) z - s) u w := by
  let A : Set (WithTop NNReal) := (fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | s+u < L t w}
  let B : Set (WithTop NNReal) := (fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | u < L (T+t) w - s}
  have he : A = (fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B := by
    ext a
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hle : T ≤ t := by
        by_contra! hn
        exact (not_lt_of_ge (show L t w ≤ s+u from (hBefore t hn).trans le_self_add)) ht
      refine ⟨((t-T : NNReal) : WithTop NNReal),⟨t-T,?_,rfl⟩,?_⟩
      · change u < L (T+(t-T)) w-s
        rw [add_comm T,tsub_add_cancel_of_le hle]
        exact lt_tsub_iff_right.mpr (by simpa [add_comm] using ht)
      · change (T : WithTop NNReal)+((t-T : NNReal) : WithTop NNReal) = (t : WithTop NNReal)
        rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hle]
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      refine ⟨T+t,?_,WithTop.coe_add _ _⟩
      change u < L (T+t) w - s at ht
      simpa [add_comm] using (lt_tsub_iff_right.mp ht)
  change sInf A = (T : WithTop NNReal)+sInf B
  rw [he]
  apply le_antisymm
  · by_cases hB : B.Nonempty
    · obtain ⟨b,hb⟩ := hB
      obtain ⟨v,hv,rfl⟩ := hb
      have hfin : sInf ((fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B) ≠ ⊤ :=
        ne_top_of_le_ne_top ((show ((T+v : NNReal) : WithTop NNReal) ≠ ⊤ from WithTop.coe_ne_top))
          (by simpa only [WithTop.coe_add] using
            (sInf_le (show (T : WithTop NNReal)+(v : WithTop NNReal) ∈
              (fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B from
              ⟨v,⟨v,hv,rfl⟩,rfl⟩)))
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hTr : T ≤ r := by
        apply WithTop.coe_le_coe.mp
        rw [hr]
        apply le_sInf
        rintro _ ⟨b,hb,rfl⟩
        exact le_self_add
      have hbound : ((r-T : NNReal) : WithTop NNReal) ≤ sInf B := by
        apply le_sInf
        rintro _ ⟨t,ht,rfl⟩
        apply WithTop.coe_le_coe.mpr
        apply tsub_le_iff_right.mpr
        apply WithTop.coe_le_coe.mp
        rw [hr,WithTop.coe_add]
        exact sInf_le ⟨t,⟨t,ht,rfl⟩,by rw [add_comm]⟩
      calc
        _ = (r : WithTop NNReal) := hr.symm
        _ = (T : WithTop NNReal)+((r-T : NNReal) : WithTop NNReal) := by
          rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hTr]
        _ ≤ _ := add_le_add_right hbound _
    · rw [Set.not_nonempty_iff_eq_empty.mp hB,Set.image_empty,sInf_empty,WithTop.add_top]
  · apply le_sInf
    rintro _ ⟨b,hb,rfl⟩
    exact add_le_add_right (sInf_le hb) _

private theorem leftInverseClockTranslationAcrossJumpV8 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) (hu : 0 < u) :
    excursionInverseClockLeftV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockLeftV2
        (fun t z => L (T+t) z - s) u w := by
  let K : NNReal → Omega → NNReal := fun t z => L (T+t) z - s
  let R (v : NNReal) := excursionInverseClockV2 L v w
  let S (v : NNReal) := excursionInverseClockV2 K v w
  have hR : Monotone R := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans_lt ht,rfl⟩
  have htr (v : NNReal) : R (s+v) = (T : WithTop NNReal) + S v :=
    rightInverseClockTranslationAcrossJumpV8 L w T s v hBefore
  have hs : s+u ≠ 0 := ne_of_gt (lt_of_lt_of_le hu (by rw [add_comm]; exact le_self_add))
  rw [excursionInverseClockLeftV2,if_neg hs,excursionInverseClockLeftV2,if_neg hu.ne']
  change sSup (R '' {v | v < s+u}) =
    (T : WithTop NNReal) + sSup (S '' {v | v < u})
  let A := sSup (R '' {v | v < s+u})
  let B := sSup (S '' {v | v < u})
  have hS0 : S 0 ≤ B := le_sSup ⟨0,hu,rfl⟩
  have hbase : (T : WithTop NNReal) + S 0 ≤ A := by
    rw [← htr,add_zero]
    exact le_sSup ⟨s,lt_add_of_pos_right _ hu,rfl⟩
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v,hv,rfl⟩
    by_cases hvs : v ≤ s
    · calc
        R v ≤ R s := hR hvs
        _ = (T : WithTop NNReal) + S 0 := by simpa using htr 0
        _ ≤ _ := add_le_add_right hS0 _
    · have hle : s ≤ v := le_of_not_ge hvs
      have hv' : v-s < u := by
        apply (tsub_lt_iff_right hle).mpr
        simpa [add_comm] using hv
      calc
        R v = R (s+(v-s)) := by rw [add_comm s,tsub_add_cancel_of_le hle]
        _ = _ + S (v-s) := htr _
        _ ≤ _ := add_le_add_right (show S (v-s) ≤ B from le_sSup ⟨v-s,hv',rfl⟩) _
  · change (T : WithTop NNReal)+B ≤ A
    by_cases hA : A = ⊤
    · rw [hA]; exact le_top
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hA
      have hTa : T ≤ a := by
        apply WithTop.coe_le_coe.mp
        rw [ha]
        exact le_self_add.trans hbase
      have hB : B ≤ ((a-T : NNReal) : WithTop NNReal) := by
        apply sSup_le
        rintro _ ⟨v,hv,rfl⟩
        have hb : (T : WithTop NNReal)+S v ≤ A := by
          rw [← htr]
          exact le_sSup ⟨s+v,(show s+v < s+u from add_lt_add_right (show v<u from hv) s),rfl⟩
        have hfin : S v ≠ ⊤ := by
          intro he
          rw [he,WithTop.add_top] at hb
          exact hA (top_le_iff.mp hb)
        obtain ⟨b,hb'⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hb',← ha,← WithTop.coe_add,WithTop.coe_le_coe] at hb
        rw [← hb',WithTop.coe_le_coe]
        exact (le_tsub_iff_left hTa).mpr (by simpa [add_comm] using hb)
      calc
        _ ≤ (T : WithTop NNReal)+((a-T : NNReal) : WithTop NNReal) :=
          add_le_add_right hB _
        _ = (a : WithTop NNReal) := by rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hTa]
        _ = A := ha

private theorem canonicalExcursionDataTranslationAcrossClockJumpV8 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s u : NNReal)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) (hu : 0 < u)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    indexedExcursionDataV2 X L (s+u) w =
      indexedExcursionDataV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-s) u w := by
  classical
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-s
  let a := excursionInverseClockLeftV2 K u w
  let b := excursionInverseClockV2 K u w
  have ha := leftInverseClockTranslationAcrossJumpV8 L w T s u hBefore hu
  have hb := rightInverseClockTranslationAcrossJumpV8 L w T s u hBefore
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

private theorem totalLocalTimeTranslationAcrossClockJumpV8 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s : NNReal) (hm : Monotone (fun t => L t w))
    (hT : s ≤ L T w)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) :
    totalLocalTimeV2 L w =
      (s:WithTop NNReal) + totalLocalTimeV2 (fun t z => L (T+t) z-s) w := by
  let K (r : NNReal) := L (T+r) w-s
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 (fun t z => L (T+t) z-s) w
  have hU (r : NNReal) : (L r w:WithTop NNReal) ≤ U := le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) r
  have hV (r : NNReal) : (K r:WithTop NNReal) ≤ V := le_iSup (fun t : NNReal => (K t : WithTop NNReal)) r
  have he (r : NNReal) : s+K r = L (T+r) w := by
    dsimp [K]
    rw [add_comm,tsub_add_cancel_of_le (hT.trans (hm le_self_add))]
  change U = (s:WithTop NNReal)+V
  apply le_antisymm
  · apply iSup_le
    intro r
    by_cases hr : r < T
    · exact (WithTop.coe_le_coe.mpr (hBefore r hr)).trans le_self_add
    · have hr' : T ≤ r := le_of_not_gt hr
      have hs := he (r-T)
      rw [add_comm T,tsub_add_cancel_of_le hr'] at hs
      rw [← hs,WithTop.coe_add]
      exact add_le_add_right (hV _) _
  · by_cases htop : U = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp htop
      have hsb : s ≤ b := by
        have h := hU T
        rw [← hb] at h
        exact hT.trans (WithTop.coe_le_coe.mp h)
      have hvb : V ≤ ((b-s:NNReal):WithTop NNReal) := by
        apply iSup_le
        intro r
        apply WithTop.coe_le_coe.mpr
        apply tsub_le_iff_right.mpr
        have h := hU (T+r)
        rw [← hb,← he] at h
        have hh := WithTop.coe_le_coe.mp h
        simpa only [he,tsub_add_cancel_of_le hsb] using hh
      calc
        (s:WithTop NNReal)+V ≤ (s:WithTop NNReal)+((b-s:NNReal):WithTop NNReal) :=
          add_le_add_right hvb _
        _ = U := by rw [← WithTop.coe_add,add_comm,tsub_add_cancel_of_le hsb,hb]

private theorem terminalExcursionTranslationAcrossClockJumpV8 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : s ≤ L T w)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w)
    (hs : (s : WithTop NNReal) < totalLocalTimeV2 L w) :
    terminalExcursionV2 X L w =
      terminalExcursionV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-s) w := by
  classical
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-s
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 K w
  have hUV : U = (s : WithTop NNReal) + V :=
    totalLocalTimeTranslationAcrossClockJumpV8 L w T s hm hT hBefore
  change terminalExcursionV2 X L w = terminalExcursionV2 Y K w
  change (s : WithTop NNReal) < U at hs
  change (if U = ⊤ then none else indexedExcursionV2 X L (U.untopD 0) w) =
    (if V = ⊤ then none else indexedExcursionV2 Y K (V.untopD 0) w)
  by_cases hv : V = ⊤
  · have hu : U = ⊤ := by rw [hUV,hv,WithTop.add_top]
    simp only [hu,hv,if_true]
  · obtain ⟨v, hv'⟩ := WithTop.ne_top_iff_exists.mp hv
    have hu : U = ((s+v : NNReal) : WithTop NNReal) := by rw [hUV,← hv',WithTop.coe_add]
    have hpos : 0 < v := by
      rw [hu,WithTop.coe_lt_coe] at hs
      exact (lt_add_iff_pos_right s).mp hs
    rw [hu,← hv']
    simp only [WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    unfold indexedExcursionV2
    rw [canonicalExcursionDataTranslationAcrossClockJumpV8 X L w T s v hBefore hpos hB hX]

private theorem canonicalPreterminalConfigurationTranslationAcrossClockJumpV8 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : s ≤ L T w)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    let Y := fun r z => X (T+r) z-X T z
    let K := fun r z => L (T+r) z-s
    (preterminalExcursionConfigurationV2 X L w).restrict {z | s < z.1} =
      (preterminalExcursionConfigurationV2 Y K w).map
        (fun z : NNReal × ExcursionMarkV2 => (s+z.1,z.2)) := by
  classical
  dsimp only
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-s
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 K w
  have hUV : U = (s:WithTop NNReal)+V :=
    totalLocalTimeTranslationAcrossClockJumpV8 L w T s hm hT hBefore
  have hmark (u : NNReal) (hu : 0 < u) :
      indexedExcursionV2 X L (s+u) w = indexedExcursionV2 Y K u w := by
    unfold indexedExcursionV2
    rw [canonicalExcursionDataTranslationAcrossClockJumpV8 X L w T s u hBefore hu hB hX]
  let E := NNReal × ExcursionMarkV2
  let A : Set E := {z | 0 < z.1 ∧ (z.1:WithTop NNReal) < U ∧
      indexedExcursionV2 X L z.1 w = some z.2}
  let B : Set E := {z | 0 < z.1 ∧ (z.1:WithTop NNReal) < V ∧
      indexedExcursionV2 Y K z.1 w = some z.2}
  let C : Set A := {z | s < z.val.1}
  let f : E → E := fun z => (s+z.1,z.2)
  have hf : Measurable f := by
    exact (measurable_const.add measurable_fst).prodMk measurable_snd
  have hto (z : B) : f z.val ∈ A := by
    refine ⟨lt_of_lt_of_le z.property.1 (by change z.val.1 ≤ s+z.val.1; rw [add_comm]; exact le_self_add),?_,?_⟩
    · change ((s+z.val.1:NNReal):WithTop NNReal) < U
      rw [WithTop.coe_add,hUV,WithTop.add_lt_add_iff_left WithTop.coe_ne_top]
      exact z.property.2.1
    · change indexedExcursionV2 X L (s+z.val.1) w = some z.val.2
      rw [hmark _ z.property.1]
      exact z.property.2.2
  let forward (z : B) : C := ⟨⟨f z.val,hto z⟩,lt_add_of_pos_right _ z.property.1⟩
  let g (z : C) : E := (z.val.val.1-s,z.val.val.2)
  have hg (z : C) : g z ∈ B := by
    have hs : s < z.val.val.1 := z.property
    have hu : 0 < z.val.val.1-s := tsub_pos_of_lt hs
    have he : s+(z.val.val.1-s) = z.val.val.1 := by
      rw [add_comm,tsub_add_cancel_of_le hs.le]
    refine ⟨hu,?_,?_⟩
    · change ((z.val.val.1-s:NNReal):WithTop NNReal) < V
      apply (WithTop.add_lt_add_iff_left (x:=(s:WithTop NNReal)) WithTop.coe_ne_top).mp
      rw [← WithTop.coe_add,he,← hUV]
      exact z.val.property.2.1
    · change indexedExcursionV2 Y K (z.val.val.1-s) w = some z.val.val.2
      rw [← hmark _ hu,he]
      exact z.val.property.2.2
  let backward (z : C) : B := ⟨g z,hg z⟩
  let e : B ≃ C :=
    { toFun := forward, invFun := backward
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · change s+z.val.1-s = z.val.1
          rw [add_comm,add_tsub_cancel_right]
        · rfl
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change s+(z.val.val.1-s) = z.val.val.1
          rw [add_comm,tsub_add_cancel_of_le z.property.le]
        · rfl }
  have hR : MeasurableSet {z : E | s < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  ext D hD
  change (Measure.sum (fun a : A => Measure.dirac a.val)).restrict {z : E | s < z.1} D =
    ((Measure.sum (fun b : B => Measure.dirac b.val)).map f) D
  rw [Measure.restrict_apply hD,Measure.map_apply hf hD,Measure.sum_apply _ (hD.inter hR),
    Measure.sum_apply _ (hf hD)]
  let H (a : A) := Measure.dirac a.val D
  have hcount (a : A) : Measure.dirac a.val (D ∩ {z : E | s < z.1}) =
      C.indicator H a := by
    rw [Measure.dirac_apply' _ (hD.inter hR)]
    by_cases ha : a ∈ C
    · rw [indicator_of_mem ha]
      dsimp [H]
      rw [Measure.dirac_apply' _ hD]
      by_cases hd : a.val ∈ D
      · have hh : a.val ∈ D ∩ {z : E | s < z.1} := ⟨hd,ha⟩
        rw [indicator_of_mem hh,indicator_of_mem hd]
      · rw [indicator_of_notMem (fun h => hd h.1),indicator_of_notMem hd]
    · rw [indicator_of_notMem ha]
      rw [indicator_of_notMem (fun h => ha h.2)]
  simp_rw [hcount,← tsum_subtype C H]
  rw [← e.tsum_eq]
  apply tsum_congr
  intro b
  dsimp [H,e,forward]
  rw [Measure.dirac_apply' _ hD,Measure.dirac_apply' _ (hf hD)]
  rfl
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (T s : NNReal)
    (hMon : Monotone (fun t => L t w))
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s)
    (hCross : s < L T w)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w)
    (hValid : ∀ (r : NNReal) (z : ExcursionMarkDataV2),
      indexedExcursionDataV2 X L r w = some z → ValidExcursionMarkV2 z) :
    let Y (r : NNReal) (v : Ω) := X (T+r) v - X T v
    let K (r : NNReal) (v : Ω) := L (T+r) v - s
    (∀ (r : NNReal) (z : ExcursionMarkDataV2),
      indexedExcursionDataV2 Y K r w = some z → ValidExcursionMarkV2 z) ∧
    (totalLocalTimeV2 K w, terminalExcursionV2 Y K w, preterminalExcursionConfigurationV2 Y K w) =
    (if totalLocalTimeV2 L w = ⊤ then ⊤ else
      (((totalLocalTimeV2 L w).untopD 0-s : NNReal) : WithTop NNReal),
      terminalExcursionV2 X L w,
      ((preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1-s,a.2))) := by
  dsimp only
  let Y (r : NNReal) (v : Ω) := X (T+r) v - X T v
  let K (r : NNReal) (v : Ω) := L (T+r) v - s
  have hz0 : excursionInverseClockV2 K 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0, by simpa [K] using tsub_pos_of_lt hCross, rfl⟩
  have hLive : (s : WithTop NNReal) < totalLocalTimeV2 L w :=
    (WithTop.coe_lt_coe.mpr hCross).trans_le (le_iSup (fun t => (L t w : WithTop NNReal)) T)
  constructor
  · intro r z hz
    by_cases h0 : r = 0
    · subst r
      change indexedExcursionDataV2 Y K 0 w = some z at hz
      unfold indexedExcursionDataV2 at hz
      simp only [hz0] at hz
      have he : (none : Option ExcursionMarkDataV2) = some z := by
        simpa only [if_neg (not_lt_of_ge (show (0 : WithTop NNReal) ≤
          excursionInverseClockLeftV2 K 0 w from bot_le))] using hz
      cases he
    · apply hValid (s+r) z
      rw [canonicalExcursionDataTranslationAcrossClockJumpV8 X L w T s r hBefore
        (pos_iff_ne_zero.mpr h0) hB hX]
      exact hz
  · have hul := totalLocalTimeTranslationAcrossClockJumpV8 L w T s hMon hCross.le hBefore
    change totalLocalTimeV2 L w = (s : WithTop NNReal) + totalLocalTimeV2 K w at hul
    have hl : totalLocalTimeV2 K w = if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0-s : NNReal) : WithTop NNReal) := by
      by_cases hh : totalLocalTimeV2 K w = ⊤
      · rw [hh,WithTop.add_top] at hul
        rw [hh,hul,if_pos rfl]
      · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hh
        rw [← hv,← WithTop.coe_add] at hul
        rw [← hv,hul]
        rw [if_neg WithTop.coe_ne_top, WithTop.untopD_coe, add_comm s v, add_tsub_cancel_right]
    have ht : terminalExcursionV2 Y K w = terminalExcursionV2 X L w :=
      (terminalExcursionTranslationAcrossClockJumpV8 X L w T s hMon hCross.le hBefore hB hX hLive).symm
    let E := NNReal × ExcursionMarkV2
    let f : E → E := fun a => (s+a.1,a.2)
    let j : E → E := fun a => (a.1-s,a.2)
    have hmf : Measurable f := (measurable_const.add measurable_fst).prodMk measurable_snd
    have hmj : Measurable j := (measurable_fst.sub measurable_const).prodMk measurable_snd
    have hcfg : (preterminalExcursionConfigurationV2 X L w).restrict
        {a | s < a.1} = (preterminalExcursionConfigurationV2 Y K w).map f :=
      canonicalPreterminalConfigurationTranslationAcrossClockJumpV8 X L w T s hMon hCross.le hBefore hB hX
    have hjf : j ∘ f = id := by
      funext a
      simp [f,j, Function.comp_def,add_tsub_cancel_left]
    have hcfg' : preterminalExcursionConfigurationV2 Y K w =
        ((preterminalExcursionConfigurationV2 X L w).restrict {a | s < a.1}).map j := by
      rw [hcfg,Measure.map_map hmj hmf,hjf,Measure.map_id]
    exact congrArg₂ Prod.mk hl (congrArg₂ Prod.mk ht hcfg')

