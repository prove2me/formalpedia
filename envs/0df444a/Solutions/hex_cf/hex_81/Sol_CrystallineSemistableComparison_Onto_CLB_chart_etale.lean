-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.CLB.chart_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:54.701236+00:00
-- url     : https://prove2.me/submissions/07e87e24-2c11-4f64-8251-91e4c456eb1f

import Mathlib
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
import Theorems.hex_3f.hex_d6.Thm_CrystallineSemistableComparison_Onto_CLB_chart_etale_of_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB
namespace CrystallineSemistableComparison.Onto.CLB
theorem _root_.solution {K A B : Type} [CommRing K] [CommRing A] [CommRing B] {n d : ℕ} (s : K →+* A) (x : Fin n → A)
    (t : Fin d → A) (het : (MvPolynomial.eval₂Hom s (Sum.elim x t) : MvPolynomial (Fin n ⊕ Fin d) K →+* A).Etale)
    (φ : A →+* B) (u : Fin d → B) (k : Fin d) (hs : Function.Surjective (MvPolynomial.eval₂Hom φ u))
    (hr : RingHom.ker (MvPolynomial.eval₂Hom φ u) = Ideal.span (insert (MvPolynomial.X k - 1)
      (Set.range fun j => MvPolynomial.C (t j) - MvPolynomial.C (t k) * MvPolynomial.X j))) :
    (MvPolynomial.eval₂Hom (φ.comp s) (Sum.elim (φ ∘ x) (fun j => if j = k then φ (t k) else u j)) :
      MvPolynomial (Fin n ⊕ Fin d) K →+* B).Etale := by
  have hk1 : u k = 1 := by
    have hm : MvPolynomial.X k - 1 ∈ RingHom.ker (MvPolynomial.eval₂Hom φ u) := by
      rw [hr]; exact Ideal.subset_span (Set.mem_insert _ _)
    have := (RingHom.mem_ker).1 hm
    simpa [sub_eq_zero] using this
  have htj : ∀ j, φ (t j) = φ (t k) * u j := by
    intro j
    have hm : MvPolynomial.C (t j) - MvPolynomial.C (t k) * MvPolynomial.X j ∈ RingHom.ker (MvPolynomial.eval₂Hom φ u) := by
      rw [hr]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    have := (RingHom.mem_ker).1 hm
    simpa [sub_eq_zero] using this
  refine chart_etale_of_univ (MvPolynomial.eval₂Hom s (Sum.elim x t)) (chartMapKXT (K := K) (n := n) k) φ _ het ?_ ?_ ?_
  · refine MvPolynomial.ringHom_ext (fun r => by simp [chartMapKXT]) (fun v => ?_)
    rcases v with i | j
    · simp [chartMapKXT]
    · by_cases hj : j = k
      · subst hj; simp [chartMapKXT]
      · simp [chartMapKXT, hj, htj j]
  · intro T _ α β hαβ
    have hX : ∀ v, α (MvPolynomial.eval₂Hom s (Sum.elim x t) (MvPolynomial.X v)) =
        β (chartMapKXT (K := K) (n := n) k (MvPolynomial.X v)) := fun v => RingHom.congr_fun hαβ _
    have hC : ∀ c, α (s c) = β (MvPolynomial.C c) := by
      intro c
      have := RingHom.congr_fun hαβ (MvPolynomial.C c)
      simpa [chartMapKXT] using this
    have hXk : α (t k) = β (MvPolynomial.X (Sum.inr k)) := by
      have := hX (Sum.inr k); simpa [chartMapKXT] using this
    have hXj : ∀ j, j ≠ k → α (t j) = β (MvPolynomial.X (Sum.inr k)) * β (MvPolynomial.X (Sum.inr j)) := by
      intro j hj; have := hX (Sum.inr j); simpa [chartMapKXT, hj] using this
    have hXi : ∀ i, α (x i) = β (MvPolynomial.X (Sum.inl i)) := by
      intro i; have := hX (Sum.inl i); simpa [chartMapKXT] using this
    let γ0 : MvPolynomial (Fin d) A →+* T :=
      MvPolynomial.eval₂Hom α (fun j => if j = k then 1 else β (MvPolynomial.X (Sum.inr j)))
    have hle : RingHom.ker (MvPolynomial.eval₂Hom φ u) ≤ RingHom.ker γ0 := by
      rw [hr, Ideal.span_le]
      rintro p (rfl | ⟨j, rfl⟩)
      · simp [γ0]
      · by_cases hj : j = k
        · subst hj; simp [γ0]
        · simp [γ0, hj, hXj j hj, hXk]
    let γ := (RingHom.liftOfSurjective (MvPolynomial.eval₂Hom φ u) hs) ⟨γ0, hle⟩
    have hγ : ∀ p, γ (MvPolynomial.eval₂Hom φ u p) = γ0 p := fun p =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ p
    refine ⟨γ, ?_, ?_⟩
    · ext a
      have := hγ (MvPolynomial.C a)
      simpa [γ0] using this
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
      · have := hγ (MvPolynomial.C (s c))
        simp only [MvPolynomial.eval₂Hom_C, γ0] at this
        simp [this, hC]
      · rcases v with i | j
        · have := hγ (MvPolynomial.C (x i))
          simp only [MvPolynomial.eval₂Hom_C, γ0] at this
          simp [this, hXi]
        · by_cases hj : j = k
          · subst hj
            have := hγ (MvPolynomial.C (t j))
            simp only [MvPolynomial.eval₂Hom_C, γ0] at this
            simp [this, hXk]
          · have := hγ (MvPolynomial.X j)
            simpa [γ0, hj] using this
  · intro T _ γ γ' h1 h2
    have hc : γ.comp (MvPolynomial.eval₂Hom φ u) = γ'.comp (MvPolynomial.eval₂Hom φ u) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
      · simpa using RingHom.congr_fun h1 a
      · by_cases hj : j = k
        · subst hj; simp [hk1]
        · have := RingHom.congr_fun h2 (MvPolynomial.X (Sum.inr j))
          simpa [hj] using this
    ext b
    obtain ⟨p, rfl⟩ := hs b
    exact RingHom.congr_fun hc p
end CrystallineSemistableComparison.Onto.CLB
