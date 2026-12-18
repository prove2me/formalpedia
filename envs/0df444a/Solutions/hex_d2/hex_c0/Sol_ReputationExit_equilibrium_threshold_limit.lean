-- Prove2me | solution 1 for ReputationExit.equilibrium_threshold_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:20:05.420499+00:00
-- url     : https://prove2.me/submissions/22bbfea6-802c-4e94-b27a-e7776b10a2e8

import Theorems.hex_88.hex_01.Thm_ReputationExit_crossing_localization
import Theorems.hex_7f.hex_d8.Thm_ReputationExit_threshold_small_noise
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

noncomputable section

/-- A chosen critical-state map for every noise level. -/
def ThrC (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1)
    (ς : ℝ) : ℝ → ℝ :=
  if h : 0 < ς then Classical.choose (cutoff_threshold G h hqpos hqi hq1) else fun _ => 0

lemma ThrC_spec (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) {ς : ℝ} (hς : 0 < ς) :
    StrictMono (ThrC G hqpos hqi hq1 ς) ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ ThrC G hqpos hqi hq1 ς x := by
  unfold ThrC; rw [dif_pos hς]
  exact Classical.choose_spec (cutoff_threshold G hς hqpos hqi hq1)

lemma evIoo {P : ℝ → Prop} (h : ∀ᶠ ς in 𝓝[>] (0 : ℝ), P ς) :
    ∃ ς0 > 0, ∀ ς ∈ Ioo (0 : ℝ) ς0, P ς := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun ς hς => hsub hς⟩

theorem equilibrium_threshold_limit_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ x, G.gain ς c (RegimeGame.cutoff x).1 x = 0 →
        |x - 1 / (1 + c)| < η ∧ ∀ θh : ℝ → ℝ,
          (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) →
          |θh x - 1 / (1 + c)| < η := by
  set θc : ℝ := 1 / (1 + c) with hθc
  have hθc0 : 0 < θc := by rw [hθc]; positivity
  have hθc1 : θc < 1 := by rw [hθc, div_lt_one (by linarith)]; linarith
  set δ : ℝ := min η (min θc (1 - θc)) / 2 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; apply half_pos; exact lt_min hη (lt_min hθc0 (by linarith))
  have hδη : δ < η := by
    have : min η (min θc (1 - θc)) ≤ η := min_le_left _ _
    rw [hδ]; linarith
  have hδθ : δ < θc := by
    have : min η (min θc (1 - θc)) ≤ θc := (min_le_right _ _).trans (min_le_left _ _)
    rw [hδ]; linarith
  have hδθ' : δ < 1 - θc := by
    have : min η (min θc (1 - θc)) ≤ 1 - θc := (min_le_right _ _).trans (min_le_right _ _)
    rw [hδ]; linarith
  obtain ⟨ς1, hς1, H⟩ :=
    crossing_localization G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi hc hδ0
  set T := ThrC G hqpos hqi hq1 with hT
  -- limits of the critical states at the two endpoints
  have hlim : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Tendsto (fun ς => T ς a) (𝓝[>] 0) (𝓝 a) := by
    intro a ha0 ha1
    have := threshold_small_noise G hqpos hqi hq1 a (fun ς => T ς a)
      (fun ς hς θ => (ThrC_spec G hqpos hqi hq1 hς).2 a θ)
    rwa [min_eq_left ha1, max_eq_right ha0] at this
  have hA := hlim (θc - δ) (by linarith) (by linarith)
  have hB := hlim (θc + δ) (by linarith) (by linarith)
  obtain ⟨ς2, hς2, H2⟩ := evIoo (hA.eventually (Ioi_mem_nhds (show θc - η < θc - δ by linarith)))
  obtain ⟨ς3, hς3, H3⟩ := evIoo (hB.eventually (Iio_mem_nhds (show θc + δ < θc + η by linarith)))
  refine ⟨min ς1 (min ς2 ς3), lt_min hς1 (lt_min hς2 hς3), fun ς hς hA3 x hx => ?_⟩
  have hςpos : 0 < ς := hς.1
  have h1 : ς ∈ Ioo 0 ς1 := ⟨hςpos, hς.2.trans_le (min_le_left _ _)⟩
  have h2 : ς ∈ Ioo 0 ς2 := ⟨hςpos, hς.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h3 : ς ∈ Ioo 0 ς3 := ⟨hςpos, hς.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Hpos, Hneg⟩ := H ς h1 hA3
  have hxa : θc - δ < x := by
    by_contra hle; push Not at hle
    have := Hpos x hle; rw [hx] at this; exact lt_irrefl _ this
  have hxb : x < θc + δ := by
    by_contra hle; push Not at hle
    have := Hneg x hle; rw [hx] at this; exact lt_irrefl _ this
  refine ⟨abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩, fun θh hθh => ?_⟩
  obtain ⟨hmono, hspec⟩ := ThrC_spec G hqpos hqi hq1 hςpos
  have heq : ∀ k, θh k = T ς k := fun k =>
    le_antisymm ((hspec k (θh k)).1 ((hθh k (θh k)).2 le_rfl))
      ((hθh k (T ς k)).1 ((hspec k (T ς k)).2 le_rfl))
  have ha := H2 ς h2
  have hb := H3 ς h3
  change θc - η < T ς (θc - δ) at ha
  change T ς (θc + δ) < θc + η at hb
  have m1 := hmono hxa
  have m2 := hmono hxb
  rw [heq]
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

end

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ x, G.gain ς c (RegimeGame.cutoff x).1 x = 0 →
        |x - 1 / (1 + c)| < η ∧ ∀ θh : ℝ → ℝ,
          (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) →
          |θh x - 1 / (1 + c)| < η :=
  ReputationExit.equilibrium_threshold_limit_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi hc hη
