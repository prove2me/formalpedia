-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:08:11.825503+00:00
-- url     : https://prove2.me/submissions/d72d6a66-b3f4-47fb-9222-19cc0f94a7eb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_db.hex_d5.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_identity
import Theorems.hex_e6.hex_9c.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_drift
import Theorems.hex_ff.hex_b2.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_filtration
import Theorems.hex_4f.hex_18.Thm_RankBasedSDI_LoadBalancing_progressive_derivative
import Theorems.hex_a3.hex_da.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_skorokhod_limit
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_p41ii

open RankBasedSDI.LoadBalancing

variable {N : ℕ}

/-- Block projections of `ℝ^{5N} = ℝ^N × ℝ^N × ℝ^N × ℝ^N × ℝ^N`. -/
def xp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N i))))
def lp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.natAdd N i))))
def ep (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.natAdd (N + N) i)))
def sp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.natAdd (N + N + N) i))
def pp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.natAdd (N + N + N + N) i)

theorem recon (v : Fin (N + N + N + N + N) → ℝ) :
    Fin.append (Fin.append (Fin.append (Fin.append (xp v) (lp v)) (ep v)) (sp v)) (pp v) = v := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun p => ?_) j
  · simp only [Fin.append_left]
    refine Fin.addCases (fun a => ?_) (fun s => ?_) a
    · simp only [Fin.append_left]
      refine Fin.addCases (fun a => ?_) (fun e => ?_) a
      · simp only [Fin.append_left]
        refine Fin.addCases (fun x => ?_) (fun l => ?_) a
        · simp only [Fin.append_left]; rfl
        · simp only [Fin.append_right]; rfl
      · simp only [Fin.append_right]; rfl
    · simp only [Fin.append_right]; rfl
  · simp only [Fin.append_right]; rfl

section
variable (x l e s p : Fin N → ℝ)
theorem xp_app : xp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = x := by
  funext i; simp only [xp, Fin.append_left]
theorem lp_app : lp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = l := by
  funext i; simp only [lp, Fin.append_left, Fin.append_right]
theorem ep_app : ep (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = e := by
  funext i; simp only [ep, Fin.append_left, Fin.append_right]
theorem sp_app : sp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = s := by
  funext i; simp only [sp, Fin.append_left, Fin.append_right]
theorem pp_app : pp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = p := by
  funext i; simp only [pp, Fin.append_right]
end
theorem proj_meas (k : Fin (N + N + N + N + N)) : Measurable (fun v : Fin (N + N + N + N + N) → ℝ => v k) :=
  measurable_pi_apply k

theorem xp_meas : Measurable (xp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem lp_meas : Measurable (lp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem ep_meas : Measurable (ep (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem sp_meas : Measurable (sp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem pp_meas : Measurable (pp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem skReg_ge {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : ContinuousOn u (Set.Icc 0 t)) :
    -u t ≤ skorokhodReg u t := by
  unfold skorokhodReg
  have hbdd : BddAbove ((fun s => max (-u s) 0) '' Set.Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (ContinuousOn.sup (continuous_neg.comp_continuousOn hu) continuousOn_const)).bddAbove
  exact (le_max_left _ _).trans (le_csSup hbdd ⟨t, ⟨ht, le_rfl⟩, rfl⟩)

theorem coupling_congr_lim {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (W W' : Ω' → ℝ → Fin m → ℝ) (h : CouplingConverges P P' Z W)
    (heq : ∀ᵐ ω ∂P', ∀ t : ℝ, 0 ≤ t → W ω t = W' ω t) : CouplingConverges P P' Z W' := by
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl, hcad, hconv⟩ := h
  have hWW : IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => W' ω t) P' P' := by
    refine IdentDistrib.of_ae_eq hYl.aemeasurable_snd ?_
    filter_upwards [heq] with ω hω
    funext t
    exact hω t t.2
  exact ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl.trans hWW, hcad, hconv⟩


end Aux_RankBasedSDI_p41ii

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_p41ii in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω' : Type) [mΩ' : MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X L E Sl Pl : Ω' → ℝ → Fin N → ℝ)
    (hcont : ∀ᵐ ω ∂P', ∀ i : Fin N, ContinuousOn (fun t => X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => L ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => Sl ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => Pl ω t i) (Set.Ici 0))
    (hlim : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S (φ k) ω t) (Lhat S (φ k) ω t)) (Ehat S (φ k) ω t)) (Shat S (φ k) ω t))
        (PhatSharp H (φ k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t))) :
    ∃ (F : Filtration ℝ≥0 mΩ') (Xv Lv Bv β : Ω' → ℝ → Fin N → ℝ),
      (∀ᵐ ω ∂P', ∀ t : ℝ, 0 ≤ t → Xv ω t = X ω t ∧ Lv ω t = L ω t ∧
        Bv ω t = fun i => (E ω t i - Sl ω t i) / diffSigma H i) ∧
      (∀ᵐ ω ∂P', ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ i : Fin N,
        HasDerivAt (fun s => Pl ω s i) (β ω t i) t) ∧
      IsWeakSolutionSDIR (driftB H) (driftM H) (diffSigma H) P' F Xv Lv Bv β := by
  classical
  have hσ : ∀ i, diffSigma H i ≠ 0 := fun i => (Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (H.lam_pos i) (mul_nonneg (H.mu_pos i).le (sq_nonneg _)))).ne'
  have hK1 := proposition_4_1_ii_limit_identity S H μ₀ hIC φ hφ Ω' P' X L E Sl Pl hcont hlim
  have hK2 := proposition_4_1_ii_limit_drift S H μ₀ hIC φ hφ Ω' P' X L E Sl Pl hcont hlim
  set Z : Ω' → ℝ → Fin (N + N + N + N + N) → ℝ := fun ω t => Fin.append (Fin.append
    (Fin.append (Fin.append (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t) with hZdef
  have hZm : AEMeasurable (fun ω (t : ℝ≥0) => Z ω t) P' := by
    obtain ⟨_, _, _, _, _, _, _, hYl, _, _⟩ := hlim
    exact hYl.aemeasurable_snd
  set W := hZm.mk _ with hWdef
  have hW : Measurable W := hZm.measurable_mk
  have hWeq : ∀ᵐ ω ∂P', (fun (t : ℝ≥0) => Z ω t) = W ω := hZm.ae_eq_mk
  -- the good set
  let good : Ω' → Prop := fun ω => (fun (t : ℝ≥0) => Z ω t) = W ω ∧
    (∀ i : Fin N, ContinuousOn (fun t => X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => L ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => Sl ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => Pl ω t i) (Set.Ici 0)) ∧
    (∀ i : Fin N,
      E ω 0 i = 0 ∧ Sl ω 0 i = 0 ∧ Pl ω 0 i = 0 ∧
      LipschitzOnWith (Real.toNNReal H.lam0) (fun t => Pl ω t i) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        L ω t i = skorokhodReg
          (fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i) t ∧
        X ω t i = X ω 0 i + E ω t i - Sl ω t i + driftM H i * t + Pl ω t i + L ω t i) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ v : Fin N → ℝ,
      (∀ i : Fin N, HasDerivWithinAt (fun t => Pl ω t i) (v i) (Set.Ioi s) s) →
        v ∈ driftSet (driftB H) (X ω s))
  have hgood : ∀ᵐ ω ∂P', good ω := by
    filter_upwards [hWeq, hcont, hK1, hK2] with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  set G := (toMeasurable P' {ω | ¬ good ω})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGgood : ∀ ω ∈ G, good ω := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hGae : ∀ᵐ ω ∂P', ω ∈ G := by
    have h0 : P' (toMeasurable P' {ω | ¬ good ω}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hgood
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simpa [hGdef] using hω
  -- modifications
  let md : (Ω' → ℝ → Fin N → ℝ) → Ω' → ℝ → Fin N → ℝ := fun Y ω t => if ω ∈ G then Y ω t else 0
  have md_in : ∀ (Y : Ω' → ℝ → Fin N → ℝ) ω, ω ∈ G → ∀ t, md Y ω t = Y ω t := by
    intro Y ω hω t; simp [md, hω]
  have md_out : ∀ (Y : Ω' → ℝ → Fin N → ℝ) ω, ω ∉ G → ∀ t, md Y ω t = 0 := by
    intro Y ω hω t; simp [md, hω]
  have md_meas : ∀ (Y : Ω' → ℝ → Fin N → ℝ) (q : (Fin (N + N + N + N + N) → ℝ) → Fin N → ℝ),
      Measurable q → (∀ ω t, q (Z ω t) = Y ω t) → ∀ t : ℝ≥0, Measurable (fun ω => md Y ω t) := by
    intro Y q hq hqY t
    have h1 : Measurable (fun ω => if ω ∈ G then q (W ω t) else 0) :=
      Measurable.ite hGm (hq.comp ((measurable_pi_apply t).comp hW)) measurable_const
    have heq : (fun ω => md Y ω t) = (fun ω => if ω ∈ G then q (W ω t) else 0) := by
      funext ω
      by_cases hω : ω ∈ G
      · rw [md_in Y ω hω, if_pos hω, ← hqY ω t]
        exact congrArg q (congrFun (hGgood ω hω).1 t)
      · rw [md_out Y ω hω, if_neg hω]
    rw [heq]; exact h1
  have hZx : ∀ ω t, xp (Z ω t) = X ω t := fun ω t => xp_app _ _ _ _ _
  have hZl : ∀ ω t, lp (Z ω t) = L ω t := fun ω t => lp_app _ _ _ _ _
  have hZe : ∀ ω t, ep (Z ω t) = E ω t := fun ω t => ep_app _ _ _ _ _
  have hZs : ∀ ω t, sp (Z ω t) = Sl ω t := fun ω t => sp_app _ _ _ _ _
  have hZp : ∀ ω t, pp (Z ω t) = Pl ω t := fun ω t => pp_app _ _ _ _ _
  have hmeasv : ∀ t : ℝ≥0, Measurable (fun ω => md X ω t) ∧ Measurable (fun ω => md L ω t) ∧
      Measurable (fun ω => md E ω t) ∧ Measurable (fun ω => md Sl ω t) ∧
      Measurable (fun ω => md Pl ω t) := fun t =>
    ⟨md_meas X xp xp_meas hZx t, md_meas L lp lp_meas hZl t, md_meas E ep ep_meas hZe t,
      md_meas Sl sp sp_meas hZs t, md_meas Pl pp pp_meas hZp t⟩
  have hcontv : ∀ ω (i : Fin N), ContinuousOn (fun t => md X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => md L ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => md E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => md Sl ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => md Pl ω t i) (Set.Ici 0) := by
    intro ω i
    by_cases hω : ω ∈ G
    · simp only [md_in _ ω hω]
      exact (hGgood ω hω).2.1 i
    · simp only [md_out _ ω hω, Pi.zero_apply]
      exact ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
        continuousOn_const⟩
  have hlimv : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S (φ k) ω t) (Lhat S (φ k) ω t)) (Ehat S (φ k) ω t)) (Shat S (φ k) ω t))
        (PhatSharp H (φ k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (md X ω t) (md L ω t)) (md E ω t)) (md Sl ω t)) (md Pl ω t)) := by
    refine coupling_congr_lim S.P P' _ _ _ hlim ?_
    filter_upwards [hGae] with ω hω t _
    simp only [md_in _ ω hω]
    rfl
  obtain ⟨F, hus, hbm, hXa, hLa, hPa⟩ := proposition_4_1_ii_limit_filtration S H μ₀ hIC φ hφ Ω' P'
    (md X) (md L) (md E) (md Sl) (md Pl) hmeasv hcontv hlimv
  obtain ⟨β, hβprog, hβder⟩ := progressive_derivative F (md Pl)
    (fun ω i => (hcontv ω i).2.2.2.2) hPa
  have hLip : ∀ ω ∈ G, ∀ i : Fin N, ∃ K : ℝ≥0, LipschitzOnWith K (fun t => md Pl ω t i) (Set.Ici 0) := by
    intro ω hω i
    refine ⟨Real.toNNReal H.lam0, ?_⟩
    simp only [md_in _ ω hω]
    exact ((hGgood ω hω).2.2.1 i).2.2.2.1
  have hder : ∀ ω ∈ G, ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ i : Fin N,
      HasDerivAt (fun s => Pl ω s i) (β ω t i) t := by
    intro ω hω
    filter_upwards [hβder ω (hLip ω hω)] with t ht i
    simpa only [md_in _ ω hω] using ht i
  -- the Skorokhod-limit consequences on the good set
  have hU : ∀ ω ∈ G, ∀ i : Fin N, ContinuousOn
      (fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i) (Set.Ici 0) := by
    intro ω hω i
    obtain ⟨_, _, hE, hS, hP⟩ := (hGgood ω hω).2.1 i
    exact (((continuousOn_const.add hE).sub hS).add (continuousOn_const.mul continuousOn_id)).add hP
  have hsk : ∀ ω ∈ G, ∀ i : Fin N, MonotoneOn (fun t => L ω t i) (Set.Ici 0) ∧
      StieltjesComplementary (fun t => X ω t i) (fun t => L ω t i) := by
    intro ω hω i
    obtain ⟨hX, hL, -, -, -⟩ := (hGgood ω hω).2.1 i
    obtain ⟨-, -, -, -, hid⟩ := (hGgood ω hω).2.2.1 i
    have := proposition_4_1_ii_skorokhod_limit
      (fun _ s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i)
      (fun _ t => X ω t i) (fun _ t => L ω t i)
      (fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i)
      (fun t => X ω t i) (fun t => L ω t i) (hU ω hω i) hX hL
      (fun _ t ht => hid t ht)
      (fun t _ ε hε => Eventually.of_forall fun _ s _ => by simpa using hε)
      (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
    exact this.2
  have hL0 : ∀ ω ∈ G, ∀ i : Fin N, L ω 0 i = 0 := by
    intro ω hω i
    obtain ⟨h0E, h0S, h0P, -, hid⟩ := (hGgood ω hω).2.2.1 i
    have := (hid 0 le_rfl).2
    rw [h0E, h0S, h0P] at this
    linarith
  refine ⟨F, md X, md L, fun ω t i => (md E ω t i - md Sl ω t i) / diffSigma H i, β, ?_, ?_, ?_⟩
  · filter_upwards [hGae] with ω hω t _
    simp only [md_in _ ω hω, and_self]
  · filter_upwards [hGae] with ω hω
    exact hder ω hω
  refine
    { isProbability := inferInstance
      usual := hus
      brownian := hbm
      adapted_X := hXa
      adapted_L := hLa
      progressive_β := hβprog
      continuous_X := fun ω i => (hcontv ω i).1
      nonneg_X := ?_
      regulator_L := ?_
      equation := ?_
      inclusion := ?_
      complementary := ?_ }
  · intro ω t ht i
    by_cases hω : ω ∈ G
    · rw [md_in _ ω hω]
      obtain ⟨-, -, -, -, hid⟩ := (hGgood ω hω).2.2.1 i
      obtain ⟨h1, h2⟩ := hid t ht
      have := skReg_ge ht ((hU ω hω i).mono Set.Icc_subset_Ici_self)
      rw [h2, h1]
      linarith
    · rw [md_out _ ω hω]; simp
  · intro ω i
    by_cases hω : ω ∈ G
    · simp only [md_in _ ω hω]
      exact ⟨((hGgood ω hω).2.1 i).2.1, (hsk ω hω i).1, hL0 ω hω i⟩
    · simp only [md_out _ ω hω, Pi.zero_apply]
      exact ⟨continuousOn_const, monotoneOn_const, rfl⟩
  · filter_upwards [hGae] with ω hω t ht i
    simp only [md_in _ ω hω]
    obtain ⟨h0E, h0S, h0P, hLipP, hid⟩ := (hGgood ω hω).2.2.1 i
    have hint : ∫ s in (0 : ℝ)..t, β ω s i = Pl ω t i := by
      have h1 : ∫ s in (0 : ℝ)..t, β ω s i = ∫ s in (0 : ℝ)..t, deriv (fun r => Pl ω r i) s := by
        refine intervalIntegral.integral_congr_ae ?_
        have := (ae_restrict_iff' measurableSet_Ici).1 (hder ω hω)
        filter_upwards [this] with s hs hsI
        have hs0 : s ∈ Set.Ici (0 : ℝ) := by
          rw [Set.uIoc_of_le ht] at hsI
          exact le_of_lt hsI.1
        exact ((hs hs0) i).deriv.symm
      have h2 := (hLipP.mono (by
        rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).absolutelyContinuousOnInterval
        |>.integral_deriv_eq_sub
      rw [h1, h2, h0P, sub_zero]
    rw [hint, mul_div_cancel₀ _ (hσ i), (hid t ht).2]
    ring
  · filter_upwards [hGae] with ω hω
    filter_upwards [hder ω hω, ae_restrict_mem measurableSet_Ici] with t ht ht0
    rw [md_in _ ω hω]
    exact (hGgood ω hω).2.2.2 t ht0 (β ω t) fun i => (ht i).hasDerivWithinAt
  · filter_upwards [hGae] with ω hω i
    simp only [md_in _ ω hω]
    exact (hsk ω hω i).2
