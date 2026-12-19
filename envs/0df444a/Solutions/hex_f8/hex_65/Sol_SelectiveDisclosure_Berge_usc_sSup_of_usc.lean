-- Prove2me | solution 1 for SelectiveDisclosure.Berge.usc_sSup_of_usc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:05:02.83375+00:00
-- url     : https://prove2.me/submissions/20c897b1-931e-4cf5-ad59-1c7a45dae47b

import Mathlib

open Filter Topology

theorem solution {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {G : Set (X × P)} (hG : IsClosed G) {K : Set P} (hK : IsCompact K)
    (hGK : ∀ z ∈ G, z.2 ∈ K) {f : X × P → ℝ} (hf : UpperSemicontinuousOn f G) {S : Set X}
    (hne : ∀ x ∈ S, ∃ p, (x, p) ∈ G) :
    UpperSemicontinuousOn (fun x => sSup ((fun p => f (x, p)) '' {p | (x, p) ∈ G})) S := by
  have hfib : ∀ x, IsCompact {p | (x, p) ∈ G} := fun x =>
    hK.of_isClosed_subset (hG.preimage (continuous_const.prodMk continuous_id))
      (fun p hp => hGK _ hp)
  have hcont : ∀ x, UpperSemicontinuousOn (fun p => f (x, p)) {p | (x, p) ∈ G} := fun x p hp y hy =>
    (((continuous_const.prodMk continuous_id).continuousWithinAt (s := {p | (x, p) ∈ G})
      (x := p)).tendsto_nhdsWithin (fun q hq => hq)).eventually (hf _ hp y hy)
  intro x0 hx0 y hy
  have hbdd : ∀ x, BddAbove ((fun p => f (x, p)) '' {p | (x, p) ∈ G}) := fun x =>
    (hcont x).bddAbove_of_isCompact (hfib x)
  have hP : ∀ p ∈ K, ∀ᶠ z : X × P in 𝓝 (x0, p), ((z.1, z.2) ∈ G → f (z.1, z.2) < y) := by
    intro p _
    by_cases hmem : (x0, p) ∈ G
    · have hlt : f (x0, p) < y := lt_of_le_of_lt (le_csSup (hbdd x0) ⟨p, hmem, rfl⟩) hy
      have := hf _ hmem y hlt
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [this] with z hz hzG
      exact hz hzG
    · filter_upwards [hG.isOpen_compl.mem_nhds hmem] with z hz hzG
      exact absurd hzG hz
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun x p => (x, p) ∈ G → f (x, p) < y) hP
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hxS
  obtain ⟨p0, hp0⟩ := hne x hxS
  obtain ⟨pm, hpm, hmax⟩ := (hcont x).exists_isMaxOn ⟨p0, hp0⟩ (hfib x)
  have hge : IsGreatest ((fun p => f (x, p)) '' {p | (x, p) ∈ G}) (f (x, pm)) :=
    ⟨⟨pm, hpm, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmax hp⟩
  rw [hge.csSup_eq]
  exact hx pm (hGK _ hpm) hpm
