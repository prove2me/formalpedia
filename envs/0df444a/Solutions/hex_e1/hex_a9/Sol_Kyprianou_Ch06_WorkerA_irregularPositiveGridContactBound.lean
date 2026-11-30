-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.irregularPositiveGridContactBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:46:17.852009+00:00
-- url     : https://prove2.me/submissions/6dc956c1-3af1-4287-9fde-a75cccb8dfc8

import Theorems.hex_8a.hex_c9.Thm_Kyprianou_Ch03_rawReversalFiniteCylinderV1
import Theorems.hex_44.hex_50.Thm_Kyprianou_Ch05_levyCompactRangeTightV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Immediate entrance is equivalent to arbitrarily early strictly positive hits. -/
theorem entrance_zero_iff_early {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real) :
    firstEntranceTime X 0 B w = 0 ↔
      ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B := by
  constructor
  · intro hz r hr
    by_contra! h
    have hl : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
      apply le_sInf
      rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht'
      exact h t ht ht' (by simpa only [zero_add] using hB)
    rw [hz] at hl
    exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hl)
  · intro h
    apply le_antisymm
    · by_contra! hb
      obtain ⟨v, hv, hvq⟩ := exists_between hb
      have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
      have hr : 0 < r := WithTop.coe_lt_coe.mp hv
      obtain ⟨t, ht, htr, hB⟩ := h r hr
      have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
    · exact bot_le

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hirr : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0)) :
    ∃ (T : NNReal) (R p : Real), 0 < T ∧ 0 ≤ R ∧ 0 < p ∧
      ∀ (h : NNReal) (i : Nat), (i : NNReal) * h ≤ T →
        p ≤ (P {w | (∀ j : Nat, j ≤ i → X ((i : NNReal)*h) w ≤ X ((j : NNReal)*h) w) ∧
          -R ≤ X ((i : NNReal)*h) w}).toReal := by

  classical
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hn := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  let D (n : Nat) : NNReal := 1 / ((n : NNReal) + 1)
  have hD (n : Nat) : 0 < D n := by dsimp [D]; positivity
  let G (n : Nat) : Set Omega := {w | ∀ s : NNReal, s ≤ D n → Y s w ≤ 0}
  have hG : ∃ n, P (G n) ≠ 0 := by
    by_contra! h
    have hAE : ∀ᵐ w ∂P, ∀ n, w ∉ G n := by
      rw [ae_all_iff]
      intro n
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using h n
    have hentr : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi 0) w = 0 := by
      filter_upwards [hAE,hn] with w hw he
      apply (entrance_zero_iff_early X w (Ioi 0)).mpr
      intro r hr
      obtain ⟨n, hnr⟩ : ∃ n, D n < r := exists_nat_one_div_lt hr
      have hh := hw n
      change ¬ (∀ s : NNReal, s ≤ D n → Y s w ≤ 0) at hh
      push_neg at hh
      obtain ⟨s, hs, hpos⟩ := hh
      have hs0 : 0 < s := by
        by_contra! h
        have hz : s = 0 := le_antisymm h bot_le
        simp [Y,hz] at hpos
      exact ⟨s, hs0, hs.trans_lt hnr, by simpa [Y,ne_of_gt hs0] using hpos⟩
    apply hirr
    unfold IsRegularFor
    have he : {w | firstEntranceTime X 0 (Ioi 0) w = 0} =ᵐ[P] univ := by
      filter_upwards [hentr] with w hw
      apply propext
      change firstEntranceTime X 0 (Ioi 0) w = 0 ↔ True
      simp only [hw]
    rw [measure_congr he,measure_univ]
  obtain ⟨n,hnG⟩ := hG
  let T := D n
  let p := (P (G n)).toReal / 2
  have hp : 0 < p := div_pos (ENNReal.toReal_pos hnG (measure_ne_top P _)) (by norm_num)
  have hpE : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp
  obtain ⟨R,B,hR,hBm,hB,hBae⟩ :=
    Kyprianou.Ch05.levyCompactRangeTightV1 P Y hY T (ENNReal.ofReal p) hpE
  refine ⟨T,R,p,hD n,hR,hp,?_⟩
  intro h i hi
  let s : NNReal := (i : NNReal)*h
  let A : Set Omega := {w | ∀ j : Nat, j ≤ i → Y s w ≤ Y ((j : NNReal)*h) w}
  have hA : P (G n) ≤ P A := by
    by_cases hs : s = 0
    · have he : A = univ := by
        ext w
        simp only [A,Set.mem_setOf_eq,Set.mem_univ,iff_true]
        intro j hj
        have hjt : (j : NNReal)*h ≤ s := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (show 0 ≤ h from bot_le)
        have hz : (j : NNReal)*h = 0 := le_antisymm (hs ▸ hjt) bot_le
        rw [hs,hz]
      rw [he]
      exact measure_mono (subset_univ _)
    · let J : Finset {u : NNReal // u ≤ s} :=
        Finset.univ.image (fun j : Fin (i+1) =>
          ⟨s - (j.val : NNReal)*h, tsub_le_self⟩)
      have hLaw := Kyprianou.Ch03.rawReversalFiniteCylinderV1 P Y hY s
        (pos_iff_ne_zero.mpr hs) J (fun _ => Ici (0 : Real))
        (fun _ _ => measurableSet_Ici)
      have hleft : ((fun w : Omega => fun u : {u : NNReal // u ≤ s} =>
          Y (s - (u : NNReal)) w - Y s w) ⁻¹' Set.pi (J : Set {u : NNReal // u ≤ s})
            (fun _ => Ici (0 : Real))) ⊆ A := by
        intro w hw j hj
        let k : Fin (i+1) := ⟨j, Nat.lt_succ_of_le hj⟩
        let u : {u : NNReal // u ≤ s} := ⟨s - (j : NNReal)*h,tsub_le_self⟩
        have hu : u ∈ J := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
        have hh := Set.mem_pi.mp hw u hu
        change 0 ≤ Y (s - (s - (j : NNReal)*h)) w - Y s w at hh
        have hjs : (j : NNReal)*h ≤ s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (show 0 ≤ h from bot_le)
        rw [tsub_tsub_cancel_of_le hjs] at hh
        linarith
      have hright : G n ⊆ ((fun w : Omega => fun u : {u : NNReal // u ≤ s} =>
          -(Y (u : NNReal) w)) ⁻¹' Set.pi (J : Set {u : NNReal // u ≤ s})
            (fun _ => Ici (0 : Real))) := by
        intro w hw
        apply Set.mem_pi.mpr
        intro u hu
        exact neg_nonneg.mpr (hw u.val (u.property.trans hi))
      exact (measure_mono hright).trans (hLaw.symm.le.trans (measure_mono hleft))
  let C : Set Omega := {w | (∀ j : Nat, j ≤ i →
    X ((i : NNReal)*h) w ≤ X ((j : NNReal)*h) w) ∧ -R ≤ X ((i : NNReal)*h) w}
  have hac : A ≤ᵐ[P] (C ∪ B : Set Omega) := by
    filter_upwards [hn,hBae] with w hw hwb
    intro ha
    change w ∈ C ∪ B
    by_cases hmem : w ∈ B
    · exact Or.inr hmem
    · left
      have hval := hwb hmem s ⟨bot_le,hi⟩
      have hlow := (abs_le.mp hval).1
      refine ⟨?_,?_⟩
      · intro j hj
        have hh := ha j hj
        change Y s w ≤ Y ((j : NNReal)*h) w at hh
        dsimp [Y] at hh
        simpa only [hw] using hh
      · dsimp [Y] at hlow
        simpa only [hw] using hlow
  have hh := hA.trans ((measure_mono_ae hac).trans (measure_union_le C B))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top P C,measure_ne_top P B⟩) hh
  rw [ENNReal.toReal_add (measure_ne_top P C) (measure_ne_top P B)] at hreal
  have hb := ENNReal.toReal_lt_toReal (measure_ne_top P B) ENNReal.ofReal_ne_top |>.mpr hB
  rw [ENNReal.toReal_ofReal hp.le] at hb
  change p ≤ (P C).toReal
  dsimp [p] at *
  linarith
