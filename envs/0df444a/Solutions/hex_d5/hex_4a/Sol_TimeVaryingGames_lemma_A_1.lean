-- Prove2me | solution 1 for TimeVaryingGames.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:48.247351+00:00
-- url     : https://prove2.me/submissions/fb739e46-b3cc-4892-95f8-849b4b3d9cc4

import Mathlib
import Definitions.hex_5c.hex_46.Def_TimeVaryingGames_DGF

open TimeVaryingGames Filter Topology

private lemma approx_prox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {Kc : ℝ} {h : E → ℝ} {gradh : E → E →L[ℝ] ℝ} (hdgf : IsDGF C Kc h gradh)
    {q : E} (hq : q ∈ C) : q ∈ closure (proxDomain C h) := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hK := hdgf.modulus_pos
  have hcv := (hdgf.strongConvexOn.strictConvexOn hK).convexOn
  have hδ : 0 < Kc / 8 * ε ^ 2 := by positivity
  -- Slide an affine minorant up to its first contact with the graph.
  obtain ⟨l, c, hminor, heq⟩ := hcv.exists_affine_le_of_lt (𝕜 := ℝ) hq
    (sub_lt_self (h q) hδ) hdgf.isCompact.isClosed hdgf.continuousOn.lowerSemicontinuousOn
  obtain ⟨z, hz, hmin⟩ := hdgf.isCompact.exists_isMinOn ⟨q, hq⟩
    (hdgf.continuousOn.sub l.continuous.continuousOn)
  have hsub : l ∈ subdiffOn C h z := by
    intro w hw
    have hw' : h z - l z ≤ h w - l w := isMinOn_iff.mp hmin w hw
    rw [map_sub]
    linarith only [hw']
  refine ⟨z, ⟨hz, l, hsub⟩, ?_⟩
  -- Strong convexity at the midpoint bounds the distance to the contact point.
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := hsub _ (hcv.1 hq hz ha ha hab)
  have hstrong := hdgf.strongConvexOn.2 hq hz ha ha hab
  have hz' : l z + c ≤ h z := hminor ⟨z, hz⟩
  change l q + c = h q - Kc / 8 * ε ^ 2 at heq
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hmid hstrong
  rw [dist_eq_norm]
  by_contra! hfar
  have hbound : Kc * ε ^ 2 ≤ Kc * ‖q - z‖ ^ 2 := by gcongr
  linarith only [hbound, hmid, hstrong, hz', heq, hδ]

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {Kc : ℝ} {h : E → ℝ} {gradh : E → E →L[ℝ] ℝ} (hdgf : IsDGF C Kc h gradh)
    {p : E} (hp : p ∈ C) {x : E} (hx : x ∈ proxDomain C h) {y : E →L[ℝ] ℝ}
    (hy : y ∈ subdiffOn C h x) :
    gradh x (x - p) ≤ y (x - p) := by
  let S := {u : E × E | u.1 ∈ proxDomain C h ∧ gradh u.1 u.2 ≤ y u.2}
  -- For fixed t, approximate the segment point by points admitting subgradients.
  have hpair (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (x - t • (x - p), x - p) ∈ closure S := by
    have hq : x - t • (x - p) ∈ C := by
      rw [sub_eq_add_neg, ← smul_neg, neg_sub]
      exact hdgf.strongConvexOn.1.add_smul_sub_mem hx.1 hp ⟨ht.le, ht'.le⟩
    let f : E → E × E := fun z => (z, t⁻¹ • (x - z))
    have hf : Continuous f := by unfold f; fun_prop
    have hmaps : Set.MapsTo f (proxDomain C h) S := by
      intro z hz
      refine ⟨hz, ?_⟩
      change gradh z (t⁻¹ • (x - z)) ≤ y (t⁻¹ • (x - z))
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ht).le
      have hz' := hdgf.gradh_mem z hz x hx.1
      have hy' := hy z hz.1
      rw [← neg_sub x z, map_neg] at hy'
      linarith only [hz', hy']
    simpa only [f, sub_sub_cancel, inv_smul_smul₀ ht.ne'] using
      hf.continuousWithinAt.mem_closure (approx_prox hdgf hq) hmaps
  have hlim : Tendsto (fun t : ℝ => (x - t • (x - p), x - p)) (𝓝[>] 0) (𝓝 (x, x - p)) := by
    have hc : Continuous (fun t : ℝ => (x - t • (x - p), x - p)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hmem : (x, x - p) ∈ closure S := by
    refine isClosed_closure.mem_of_tendsto hlim ?_
    have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := (nhdsGT_basis 0).mem_of_mem zero_lt_one
    exact hi.mono fun t ht => hpair t ht.1 ht.2
  have := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hg : ContinuousWithinAt (fun u : E × E => gradh u.1) S (x, x - p) :=
    (hdgf.continuousOn_gradh x hx).comp continuous_fst.continuousWithinAt (fun _ hu => hu.1)
  have hyc : ContinuousWithinAt (fun u : E × E => y u.2) S (x, x - p) :=
    (y.continuous.comp continuous_snd).continuousWithinAt
  refine le_of_tendsto_of_tendsto (hg.clm_apply continuous_snd.continuousWithinAt).tendsto
    hyc.tendsto ?_
  exact eventually_mem_nhdsWithin.mono fun _ hu => hu.2
