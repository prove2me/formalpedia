-- Prove2me | solution 1 for Mata2024.Bridges.drawdownContinuousLowerRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:42:24.189322+00:00
-- url     : https://prove2.me/submissions/9b084975-eb86-403c-8ea4-a01b46890327

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_0a.hex_69.Thm_Mata2024_Bridges_lowerRegularRestart
import Theorems.hex_86.hex_3e.Thm_Noba2021_Bridges_passageContinuityFromQLC
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_04.hex_ab.Thm_Noba2021_Bridges_runningSupAlongLeftSequence
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hB : ∀ᵐ ω ∂P, Noba2021.firstBelow M.X 0 ω = 0) (Y : ℝ≥0 → Ω → ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => Noba2021.firstAbove Y b ω) a := by
  let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => M.X t ω)
  have sup (ω : Ω) (hω : IsCadlag (fun t => M.X t ω)) :
      Monotone (S ω) ∧ (∀ t, 0 ≤ S ω t) := by
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hω
      (congrFun M.levy.start_zero ω)
    exact ⟨H.1,fun t => (H.2.1 t).2⟩
  have E (ω : Ω) (hω : IsCadlag (fun t => M.X t ω))
      (ho : ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω) (t : ℝ≥0) :
      Y t ω = S ω t-M.X t ω := by
    rw [ho t,Kyprianou.Ch03.reflectedSup]
    exact congrArg (fun z : ℝ => z-M.X t ω) (max_eq_right ((sup ω hω).2 t))
  have witness (u : WithTop ℝ≥0) (hu : u ≠ ⊤) :
      u = ((u.untopD (0:ℝ≥0):ℝ≥0):WithTop ℝ≥0) := by
    cases u with
    | top => exact (hu rfl).elim
    | coe r => simp only [WithTop.untopD_coe]
  apply Noba2021.Bridges.passageContinuityFromQLC M Y hYa hYr _ _ a
  · intro T Tn hT hTn hmo hlim
    have hQL := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F M.X M.levy M.natural
      T Tn (fun ω => (T ω).untopD 0) (fun n ω => (Tn n ω).untopD 0)
      (fun ω hw => witness _ (bne_iff_ne.mp hw)) (fun n ω hw => witness _ (bne_iff_ne.mp hw))
      hT hTn (Eventually.of_forall hmo) (Eventually.of_forall hlim)).1
    filter_upwards [hQL,M.levy.cadlag_ae,he] with ω ho hω hEq hf
    let s : ℝ≥0 := (T ω).untopD 0
    let sn (n : ℕ) : ℝ≥0 := (Tn n ω).untopD 0
    have hle (n : ℕ) : Tn n ω ≤ T ω := by
      exact ge_of_tendsto (hlim ω) ((eventually_ge_atTop n).mono fun _ hj => hmo ω hj)
    have hfin (n : ℕ) : Tn n ω ≠ ⊤ := ne_top_of_le_ne_top hf (hle n)
    have hs (n : ℕ) : sn n ≤ s := by
      apply WithTop.coe_le_coe.mp
      have hh := hle n
      conv at hh => lhs; rw [witness _ (hfin n)]
      conv at hh => rhs; rw [witness _ hf]
      exact hh
    have hsLim : Tendsto sn atTop (𝓝 s) := by
      have hh := (ENNReal.tendsto_toNNReal (a := (T ω : ℝ≥0∞)) hf).comp (hlim ω)
      exact hh
    have hXlim : Tendsto (fun n => M.X (sn n) ω) atTop (𝓝 (M.X s ω)) :=
      ho (bne_iff_ne.mpr hf)
    obtain ⟨B,hB₀,hBound⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) hω s
    have hBd : BddAbove ((fun t => M.X t ω) '' Icc 0 s) :=
      ⟨B,fun _ ⟨t,ht,htx⟩ => htx ▸ (le_abs_self _).trans (hBound t ht.2)⟩
    have hSlim := Noba2021.Bridges.runningSupAlongLeftSequence (fun t => M.X t ω) s sn hs hsLim hXlim hBd
    change Tendsto (fun n => Y (sn n) ω) atTop (𝓝 (Y s ω))
    simp only [E ω hω hEq]
    exact hSlim.sub hXlim
  · intro T hT
    have hRestart := Mata2024.Bridges.lowerRegularRestart M hB T hT (fun ω => (T ω).untopD 0)
      (fun ω hw => witness _ hw)
    filter_upwards [hRestart,M.levy.cadlag_ae,he] with ω ho hω hEq hf
    let s : ℝ≥0 := (T ω).untopD 0
    let K (t : ℝ≥0) (_ : Unit) := M.X s ω-M.X (s+t) ω
    have hK : firstAbove K 0 () = 0 := by
      have hh := ho hf
      have heq : firstAbove K 0 () =
          firstBelow (fun t (_ : Unit) => M.X (s+t) ω-M.X s ω) 0 () := by
        unfold firstAbove firstBelow
        congr 1
        ext t
        simp only [K,mem_setOf_eq,sub_pos,sub_neg]
      exact heq.trans hh
    let D (t : ℝ≥0) (_ : Unit) := Y (s+t) ω-Y s ω
    have hKD (t : ℝ≥0) : K t () ≤ D t () := by
      dsimp [K,D]
      rw [E ω hω hEq,E ω hω hEq]
      have hmono := (sup ω hω).1 (show s ≤ s+t from le_self_add)
      linarith
    have hh := (Noba2021.Bridges.strictPassageOrder K D () 0 0 le_rfl hKD).1
    rw [hK] at hh
    exact le_antisymm hh bot_le
