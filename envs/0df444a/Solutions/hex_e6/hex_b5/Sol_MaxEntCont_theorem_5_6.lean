-- Prove2me | solution 1 for MaxEntCont.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:47:53.937349+00:00
-- url     : https://prove2.me/submissions/0beaf86d-9859-41d0-b104-2bb0ba760f92

import Mathlib
import Definitions.hex_e7.hex_fd.Def_TriangleFace
import Definitions.hex_df.hex_e7.Def_MaxEntCont_faceDim
import Definitions.hex_0c.hex_64.Def_MaxEntCont_IsStable
import Theorems.hex_23.hex_85.Thm_MaxEntCont_fact_5_4
import Theorems.hex_58.hex_7f.Thm_MaxEntCont_lemma_5_5_1
import Theorems.hex_02.hex_ab.Thm_MaxEntCont_lemma_5_5_2
import Theorems.hex_f2.hex_34.Thm_MaxEntCont_theorem_5_6_two_of_one

open OAI.CanonicalFace198 MaxEntCont Filter Topology

theorem solution {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (K : Set X) (hKc : IsCompact K) (hKv : Convex ℝ K) (hK : IsStable K) (f : X →ₗ[ℝ] Y)
    (w : Y) (hw : w ∈ f '' K) (ws : ℕ → Y) (hws : ∀ i, ws i ∈ f '' K)
    (hlim : Tendsto ws atTop (𝓝 w))
    (v : X) (hv : v ∈ K) (vs : ℕ → X) (hvs : ∀ i, vs i ∈ K) (hvlim : Tendsto vs atTop (𝓝 v))
    (hfv : ∀ i, f (vs i) = ws i) (hri : v ∈ intrinsicInterior ℝ (K ∩ f ⁻¹' {w})) :
    (∀ O : Set Y, IsOpen O → (O ∩ minFace (f '' K) w).Nonempty →
        ∀ᶠ i in atTop, (O ∩ minFace (f '' K) (ws i)).Nonempty) ∧
      (faceDim (f '' K) w : ℕ∞) ≤
        Filter.liminf (fun i => (faceDim (f '' K) (ws i) : ℕ∞)) atTop := by
  have h1 : ∀ O : Set Y, IsOpen O → (O ∩ minFace (f '' K) w).Nonempty →
      ∀ᶠ i in atTop, (O ∩ minFace (f '' K) (ws i)).Nonempty := by
    intro O hO hne
    have hcont : Continuous f := f.continuous_of_finiteDimensional
    have hU_open : IsOpen (f ⁻¹' O) := hO.preimage hcont
    have himg : f '' minFace K v = minFace (f '' K) w :=
      MaxEntCont.lemma_5_5_2 K hKc hKv f w hw v hri
    have hU_ne : (f ⁻¹' O ∩ minFace K v).Nonempty := by
      rcases hne with ⟨y, hyO, hyF⟩
      rw [← himg] at hyF
      rcases hyF with ⟨x, hxF, rfl⟩
      exact ⟨x, hyO, hxF⟩
    have hlsc : IsLowerSemicontinuousFaceFunction K :=
      (MaxEntCont.fact_5_4 K hKc hKv).out 0 1 |>.mp hK
    have hev_nhds : ∀ᶠ v' in 𝓝[K] v, (f ⁻¹' O ∩ minFace K v').Nonempty :=
      hlsc v hv (f ⁻¹' O) hU_open hU_ne
    have hvs_nhds : Tendsto vs atTop (𝓝[K] v) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vs hvlim
        (Filter.Eventually.of_forall hvs)
    have hev_i : ∀ᶠ i in atTop, (f ⁻¹' O ∩ minFace K (vs i)).Nonempty :=
      hvs_nhds.eventually hev_nhds
    refine hev_i.mono (fun i hi => ?_)
    rcases hi with ⟨x, hxO, hxF⟩
    have hsub : f '' minFace K (vs i) ⊆ minFace (f '' K) (ws i) :=
      MaxEntCont.lemma_5_5_1 K hKc hKv f (ws i) (hws i) (vs i) (hvs i) (hfv i)
    exact ⟨f x, hxO, hsub ⟨x, hxF, rfl⟩⟩
  refine ⟨h1, ?_⟩
  exact MaxEntCont.theorem_5_6_two_of_one (f '' K)
    (hKc.image f.continuous_of_finiteDimensional) (hKv.linear_image f)
    w hw ws hws hlim h1
