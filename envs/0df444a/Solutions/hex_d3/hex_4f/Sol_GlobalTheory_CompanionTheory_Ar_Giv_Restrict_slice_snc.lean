-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_snc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:37:36.890132+00:00
-- url     : https://prove2.me/submissions/6bfb80b2-7318-4549-bcda-430b7e8635e6

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_holoOn_continuousOn
import Theorems.hex_3c.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_holoOn_comp
import Theorems.hex_48.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_exists_unit
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_compat_restrOpen
import Theorems.hex_97.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_slice_compat
import Theorems.hex_d3.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_coord_of_mem
import Theorems.hex_4b.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_local_div
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) (L L' : LocPot X) (s v : X → X → ℂ)
    {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X) (Dg : Set X) (B : FinHolAtlas e Dg)
    (hB : HoloMap B A Subtype.val)
    (hch : ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ Dg ↔ ψ y i = 0) (w : Dg),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i Dg hS w)
    (hs : IsSection A L s) (hsv : IsSNC A L' v ![1] ![Dg])
    (hsnc : IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg)) :
    IsSNC B (L.pullback Subtype.val hB.1) (fun x y => s x.1 y.1) m
      (fun k => Subtype.val ⁻¹' W k) := by
  intro x
  obtain ⟨ψ, hψ, hxψ, hsub, σ, hinj, hW, u, hu, hu0, he⟩ := hsnc x.1
  obtain ⟨φ, hφ, hxφ, -, σ', -, hW', u₂, hu₂, hu₂0, he₂⟩ := hsv x.1
  have hsub' : ψ.source ⊆ L.U x.1 ∩ L'.U x.1 := hsub
  obtain ⟨i, hi, hiS⟩ := coord_of_mem hW (Fin.last n) (x := x.1) (by simpa using x.2) hxψ
  obtain ⟨j, hj, hjS⟩ := coord_of_mem hW' 0 (x := x.1) x.2 hxφ
  have hiS' : ∀ y ∈ ψ.source, y ∈ Dg ↔ ψ y i = 0 := by simpa using hiS
  have hjS' : ∀ y ∈ φ.source, y ∈ Dg ↔ φ y j = 0 := hjS
  obtain ⟨h, hh, hh0, hhe⟩ := exists_unit A hψ hφ (i := i) (j := j)
    (fun y hy => (hiS' y hy.1).symm.trans (hjS' y hy.2))
  let P : X → ℂ := fun y => ∏ k : Fin n, (match σ k.castSucc with
    | some a => ψ y a ^ m k
    | none => 1)
  have hP : ContinuousOn P ψ.source := continuousOn_finset_prod _ fun k _ => by
    cases σ k.castSucc with
    | none => exact continuousOn_const
    | some a => exact ((continuous_apply a).comp_continuousOn ψ.continuousOn).pow _
  have he' : ∀ y ∈ ψ.source, s x.1 y * v x.1 y = u y * (P y * ψ y i) := by
    intro y hy
    have := he y hy
    rw [Fin.prod_univ_castSucc] at this
    simp [hi] at this
    rw [this]
    refine congrArg (fun w => u y * (w * ψ y i)) (Finset.prod_congr rfl fun k _ => ?_)
    generalize σ k.castSucc = o
    cases o <;> rfl
  have he₂' : ∀ y ∈ φ.source, v x.1 y = u₂ y * φ y j := by
    intro y hy
    have := he₂ y hy
    simpa [hj] using this
  have hsc : ContinuousOn (s x.1) (ψ.source ∩ φ.source) :=
    (holoOn_continuousOn A (hs.1 x.1) (L.isOpen_U x.1)).mono fun y hy => (hsub' hy.1).1
  obtain ⟨t, ht, ht0, hte⟩ := local_div A hsc hu hu0 hu₂ hu₂0 hh hh0 hP (fun y hy => by
    rw [← hhe y hy, ← he₂' y hy.2]; exact he' y hy.1)
  have hne : ∀ k : Fin n, ∃ o : Option (Fin e), σ k.castSucc = o.map i.succAbove := by
    intro k
    rcases hk : σ k.castSucc with _ | a
    · exact ⟨none, rfl⟩
    · have hai : a ≠ i := by
        rintro rfl
        exact (Fin.castSucc_lt_last k).ne (hinj _ _ _ hk hi)
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hai
      exact ⟨some l, rfl⟩
  choose σ₂ hσ₂ using hne
  have hWc : ∀ (k : Fin n), ∀ y ∈ ψ.source,
      (y ∈ W k ↔ ∃ a, σ k.castSucc = some a ∧ ψ y a = 0) := by
    intro k y hy
    have hk := hW k.castSucc
    constructor
    · intro hyW
      have hm : y ∈ (Fin.snoc W Dg : Fin (n + 1) → Set X) k.castSucc ∩ ψ.source :=
        ⟨by simpa using hyW, hy⟩
      rw [hk] at hm
      exact hm.2
    · intro hh'
      have hm : y ∈ {y ∈ ψ.source | ∃ i, σ k.castSucc = some i ∧ ψ y i = 0} := ⟨hy, hh'⟩
      rw [← hk] at hm
      simpa using hm.1
  have hc₀ := compat_restrOpen hψ φ.open_source
  have hsrc₀ : (ψ.restrOpen φ.source φ.open_source).source = ψ.source ∩ φ.source :=
    ψ.restrOpen_source _ _
  have hS₀ : ∀ y ∈ (ψ.restrOpen φ.source φ.open_source).source,
      y ∈ Dg ↔ (ψ.restrOpen φ.source φ.open_source) y i = 0 :=
    fun y hy => hiS' y (hsrc₀ ▸ hy).1
  have hmemS : ∀ y : Dg, y ∈ (sliceChart (ψ.restrOpen φ.source φ.open_source) i Dg hS₀ x).source ↔
      y.1 ∈ ψ.source ∩ φ.source := fun y => by
    rw [← hsrc₀]; rfl
  refine ⟨sliceChart (ψ.restrOpen φ.source φ.open_source) i Dg hS₀ x,
    slice_compat hch hS₀ x hc₀, (hmemS x).2 ⟨hxψ, hxφ⟩,
    fun y hy => (hsub' ((hmemS y).1 hy).1).1, σ₂, ?_, ?_, t ∘ Subtype.val, ?_, ?_, ?_⟩
  · intro k k' l h1 h2
    have h1' : σ k.castSucc = some (i.succAbove l) := by rw [hσ₂, h1]; rfl
    have h2' : σ k'.castSucc = some (i.succAbove l) := by rw [hσ₂, h2]; rfl
    exact Fin.castSucc_injective _ (hinj _ _ _ h1' h2')
  · intro k
    ext y
    constructor
    · rintro ⟨hyW, hys⟩
      have hy1 := (hmemS y).1 hys
      obtain ⟨a, ha, h0⟩ := (hWc k y.1 hy1.1).1 hyW
      rw [hσ₂ k] at ha
      cases hk : σ₂ k with
      | none => rw [hk] at ha; simp at ha
      | some l =>
        rw [hk] at ha
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact ⟨hys, l, rfl, h0⟩
    · rintro ⟨hys, l, hl, h0⟩
      have hy1 := (hmemS y).1 hys
      exact ⟨(hWc k y.1 hy1.1).2 ⟨i.succAbove l, by rw [hσ₂, hl]; rfl, h0⟩, hys⟩
  · have hse : (sliceChart (ψ.restrOpen φ.source φ.open_source) i Dg hS₀ x).source =
        Subtype.val ⁻¹' (ψ.source ∩ φ.source) := by
      ext y; exact hmemS y
    rw [hse]
    exact holoOn_comp B A hB ht
  · exact fun y hy => ht0 _ ((hmemS y).1 hy)
  · intro y hy
    show s x.1 y.1 = t y.1 * _
    rw [hte _ ((hmemS y).1 hy)]
    refine congrArg (t y.1 * ·) (Finset.prod_congr rfl fun k _ => ?_)
    have h := hσ₂ k
    revert h
    generalize σ k.castSucc = o1
    generalize σ₂ k = o2
    intro h
    subst h
    cases o2 <;> rfl
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
