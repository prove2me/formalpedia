-- Prove2me | solution 1 for StrongWeakEq.Existence.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:19:51.742284+00:00
-- url     : https://prove2.me/submissions/64fd9153-a252-4c9c-948a-1dd267dea239

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_ac.hex_2f.Def_StrongWeakEq_Existence_SecondOrder
import Definitions.hex_22.hex_8e.Def_StrongWeakEq_Existence_BestResponse
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point
import Theorems.hex_e9.hex_de.Thm_StrongWeakEq_Existence_best_response
import Theorems.hex_d1.hex_8d.Thm_StrongWeakEq_Existence_proposition_3_2
import Theorems.hex_df.hex_6e.Thm_StrongWeakEq_Existence_weak_of_gamma_max

namespace StrongWeakEq.Existence.ThmThreeThree
open StrongWeakEq.Existence Filter Topology Set

variable {N : ℕ} {D : Fin N → Set (Fin N → ℝ)} {f : ℝ → Fin N → (Fin N → ℝ) → ℝ}

lemma controls_compact (hcpt : ∀ i, IsCompact (D i)) : IsCompact (Controls D) := by
  have : Controls D = Set.pi univ D := by
    ext Q; exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [this]
  exact isCompact_univ_pi hcpt

lemma controls_convex (hconv : ∀ i, Convex ℝ (D i)) : Convex ℝ (Controls D) := by
  intro R1 h1 R2 h2 a b ha hb hab i
  exact hconv i (h1 i) (h2 i) ha hb hab

lemma controls_nonempty (hne : ∀ i, (D i).Nonempty) : (Controls D).Nonempty := by
  choose R hR using hne
  exact ⟨fun i => R i, hR⟩

/-- Kakutani's theorem applied to `Φ`, transported to `EuclideanSpace ℝ (Fin (N*N))`. -/
theorem exists_fixed (hS : Standing D f)
    (hne : ∀ i, (D i).Nonempty) (hconv : ∀ i, Convex ℝ (D i)) (hcpt : ∀ i, IsCompact (D i))
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    (hconc : ∀ i, ConcaveOn ℝ (D i) (f 0 i)) :
    ∃ Qs ∈ Controls D, Qs ∈ bestResponse D f Qs := by
  obtain ⟨hBR, husc⟩ := best_response D f hS hne hconv hcpt hcq hconc
  let L : Matrix (Fin N) (Fin N) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_matrix])
  have himg : ∀ (A : Set (Matrix (Fin N) (Fin N) ℝ)) y, y ∈ L '' A ↔ L.symm y ∈ A := by
    intro A y
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]; rfl
  set S := L '' Controls D with hSdef
  set Φ : EuclideanSpace ℝ (Fin (N * N)) → Set (EuclideanSpace ℝ (Fin (N * N))) :=
    fun x => L '' bestResponse D f (L.symm x) with hΦdef
  have hSc : IsCompact S := (controls_compact hcpt).image L.continuous
  have hSconv : Convex ℝ S := by
    have := (controls_convex hconv).linear_image L.toLinearEquiv.toLinearMap
    simpa using this
  have hΦ1 : ∀ x ∈ S, Kakutani1941.FixedPoint.IsClosedConvexSubset S (Φ x) := by
    intro x hx
    rw [himg] at hx
    obtain ⟨hne', hcl, hcv, hsub⟩ := hBR _ hx
    refine ⟨image_mono hsub, ?_, by simpa using hcv.linear_image L.toLinearEquiv.toLinearMap⟩
    exact L.toHomeomorph.isClosedMap _ hcl
  have hΦ2 : ∀ x ∈ S, (Φ x).Nonempty := by
    intro x hx
    rw [himg] at hx
    exact (hBR _ hx).1.image L
  have hΦ3 : Kakutani1941.FixedPoint.IsUpperSemicontinuous S Φ := by
    intro xn yn x0 y0 hxn hx0 hxlim hyn hylim
    rw [himg] at hx0 ⊢
    simp only [hΦdef, himg] at hyn
    exact husc (fun n => L.symm (xn n)) (fun n => L.symm (yn n)) (L.symm x0) (L.symm y0)
      (fun n => (himg _ _).1 (hxn n)) hx0 ((L.symm.continuous.tendsto x0).comp hxlim) hyn
      ((L.symm.continuous.tendsto y0).comp hylim)
  obtain ⟨x0, _, hx0⟩ := Kakutani1941.FixedPoint.kakutani_fixed_point hSc.isBounded hSc.isClosed
    hSconv ((controls_nonempty hne).image L) Φ hΦ1 hΦ2 hΦ3
  rw [hΦdef, himg] at hx0
  exact ⟨L.symm x0, hx0.1, hx0⟩

/-- Strict concavity makes the fixed point a strict maximizer, i.e. (3.21). -/
lemma strict_of_fixed {Qs : Matrix (Fin N) (Fin N) ℝ} (hfix : Qs ∈ bestResponse D f Qs)
    (hsc : ∀ i, StrictConcaveOn ℝ (D i) (f 0 i)) :
    ∀ i, ∀ Q ∈ Controls D, Q i ≠ Qs i → Gamma f Qs i (Q i) < Gamma f Qs i (Qs i) := by
  intro i Q hQ hne
  set P : Fin N → ℝ := fun j => payoff f Qs j
  have hm : (1/2 : ℝ) • Q i + (1/2 : ℝ) • Qs i ∈ D i :=
    (hsc i).1 (hQ i) (hfix.1 i) (by norm_num) (by norm_num) (by norm_num)
  have h1 := (hsc i).2 (hQ i) (hfix.1 i) hne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h2 := hfix.2 i _ hm
  simp only [smul_eq_mul] at h1
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
  simp only [Gamma]
  change f 0 i (Q i) + Q i ⬝ᵥ P < f 0 i (Qs i) + Qs i ⬝ᵥ P
  change _ ≤ f 0 i (Qs i) + Qs i ⬝ᵥ P at h2
  linarith

end StrongWeakEq.Existence.ThmThreeThree

open StrongWeakEq.Existence StrongWeakEq.Existence.ThmThreeThree in
theorem solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : Standing D f)
    (hne : ∀ i, (D i).Nonempty) (hconv : ∀ i, Convex ℝ (D i)) (hcpt : ∀ i, IsCompact (D i))
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    (hconc : ∀ i, ConcaveOn ℝ (D i) (f 0 i)) :
    (∃ Qs, IsWeakEquilibrium D f Qs) ∧
    (∀ ft : ℝ → Fin N → (Fin N → ℝ) → ℝ, (∀ i, StrictConcaveOn ℝ (D i) (f 0 i)) →
      SecondOrderReg D f ft → ∃ Qs, IsStrongEquilibrium D f Qs) := by
  obtain ⟨Qs, hQs, hfix⟩ := exists_fixed hS hne hconv hcpt hcq hconc
  exact ⟨⟨Qs, weak_of_gamma_max D f hS Qs hQs (fun i Q hQ => hfix.2 i (Q i) (hQ i))⟩,
    fun ft hsc hR => ⟨Qs, proposition_3_2 D f ft hS hR Qs hQs (strict_of_fixed hfix hsc)⟩⟩
