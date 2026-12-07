-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_9_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:52:56.154849+00:00
-- url     : https://prove2.me/submissions/4b832c92-fae5-4d07-bfff-ea577cf9a199

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root
import Theorems.hex_0d.hex_28.Thm_Kyprianou_Ch10_Grey_progeny_whole_discount_lower_bound
import Theorems.hex_d8.hex_5c.Thm_Kyprianou_Ch10_Grey_progeny_whole_discount_upper_bound
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_46.hex_67.Thm_Kyprianou_Ch10_Bridges_progeny_zero_rate_from_positive
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_92.hex_8e.Thm_Kyprianou_Ch10_Grey_progeny_mesh_cumulant_band
import Theorems.hex_b3.hex_bb.Thm_Kyprianou_Ch10_Grey_shifted_population_mesh_laplace
import Theorems.hex_44.hex_9c.Thm_Kyprianou_Ch10_Grey_population_cumulant_monotone_from_laplace

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

private theorem local_population_mesh_discount_band {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (hk : T.killing = 0) (x q r c a b d : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (hca : c < a) (ha : a < r) (hb : r < b) (hbd : b < d) :
    ∃ ε η : Time, 0 < ε ∧ 0 < η ∧ ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ,
      let V := ∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x
      expNegMass d (x : Mass) ≤ V ∧
        (a ≤ (n : Time)*(ε*h) → V ≤ expNegMass c (x : Mass)) := by
  obtain ⟨ε,η,hε,hη,hBand⟩ := progeny_mesh_cumulant_band T u hu
    (population_cumulant_monotone_from_laplace Y T u hu hL) hk q r c a b d hq hr hca ha hb hbd
  refine ⟨ε,η,hε,hη,?_⟩
  have hm : Antitone (fun z : Time => expNegMass z (x : Mass)) := by
    intro z₁ z₂ hz
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hz) x.coe_nonneg)))
  intro h s hh hη' hs n
  dsimp only
  rw [shifted_population_mesh_laplace Y T hB hM u hu hL x h (q*h) s (mul_pos hq hh) n]
  exact ⟨hm (hBand h s hh hη' hs n).1, fun h => hm ((hBand _ _ hh hη' hs n).2 h)⟩

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      ∀ (x q : Time), 0 < x →
        (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
          Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T hB hM hY _hAbs hIdent hk hG x q _hx
  obtain ⟨u,hu,hL⟩ := hIdent
  let E := fun d : Time => expNegMass d (x : Mass)
  have hE : Continuous E := by
    simp only [E,expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  let L := fun v : Time => ∫⁻ w, extendedProgenyLaplace v (Progeny.total Y.process w) ∂Y.law x
  let R := fun v : Time => Immigration.expNegExtended
    ((Progeny.rightInverse (Mechanism.psi T) v) * (x : Mass))
  have hPos (v : Time) (hv : 0 < v) : L v = R v := by
    obtain ⟨r,hr,hrv,hInv⟩ := positive_right_inverse_has_finite_positive_root T hk hG v hv
    have hR : R v = E r := by
      simp [R,E,hInv,Immigration.expNegExtended,expNegMass,← ENNReal.coe_mul,NNReal.coe_mul]
    have hLV : L v = ∫⁻ w, Immigration.expNegExtended
        ((v : Mass) * Progeny.total Y.process w) ∂Y.law x := by
      simp [L,extendedProgenyLaplace,hv.ne']
    have hDn (d : Time) (hd : r < d) : E d ≤ L v := by
      obtain ⟨a,ha,har⟩ := exists_between hr
      obtain ⟨b,hrb,hbd⟩ := exists_between hd
      obtain ⟨ε,η,_,hη,H⟩ := local_population_mesh_discount_band Y T hB hM u hu hL hk
        x v r 0 a b d hv hrv ha har hrb hbd
      rw [hLV]
      exact progeny_whole_discount_lower_bound Y hY x v η hη (E d)
        (fun h hh hhη n => (H h h hh hhη le_rfl n).1)
    have hUp (c : Time) (hc : c < r) : L v ≤ E c := by
      obtain ⟨a,ha,har⟩ := exists_between hc
      let b := r+1
      let d := b+1
      have hb : r < b := lt_add_of_pos_right _ one_pos
      have hd : b < d := lt_add_of_pos_right _ one_pos
      obtain ⟨ε,η,hε,hη,H⟩ := local_population_mesh_discount_band Y T hB hM u hu hL hk
        x v r c a b d hv hrv ha har hb hd
      rw [hLV]
      exact progeny_whole_discount_upper_bound Y hY x v a ε η hε hη (E c)
        (fun h s hh hhη hs n hn => (H h s hh hhη hs n).2 hn)
    rw [hR]
    apply le_antisymm
    · letI : NeBot (nhdsWithin r (Iio r)) := nhdsLT_neBot_of_exists_lt ⟨0,hr⟩
      exact ge_of_tendsto (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((show ∀ᶠ c in nhdsWithin r (Iio r), c ∈ Iio r from self_mem_nhdsWithin).mono hUp)
    · exact le_of_tendsto (hE.continuousAt.tendsto.mono_left
        (show nhdsWithin r (Ioi r) ≤ nhds r from nhdsWithin_le_nhds))
        ((show ∀ᶠ d in nhdsWithin r (Ioi r), d ∈ Ioi r from self_mem_nhdsWithin).mono hDn)
  by_cases hq : q = 0
  · subst q
    letI : IsProbabilityMeasure (Y.law x) := Y.probability x
    obtain ⟨U,hU,hEq⟩ := joint_population_version Y hY
    let f := fun p : ℝ × Ω => U (p.1.toNNReal,p.2)
    have hf : Measurable f := hU.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    let A := fun w => ∫⁻ s in Ici (0 : ℝ), f (s,w) ∂volume
    have hA : Measurable A := hf.lintegral_prod_left'
    have hEqL (v : Time) : L v = ∫⁻ w, extendedProgenyLaplace v (A w) ∂Y.law x := by
      apply lintegral_congr_ae
      filter_upwards [hEq x] with w hw
      apply congrArg (extendedProgenyLaplace v)
      exact lintegral_congr fun s => (hw s.toNNReal).symm
    change L 0 = R 0
    rw [hEqL]
    exact Kyprianou.Ch10.Bridges.progeny_zero_rate_from_positive (Y.law x) A hA T hk hG x
      (fun v hv => (hEqL v).symm.trans (hPos v hv))
  · exact hPos q (pos_iff_ne_zero.mpr hq)
