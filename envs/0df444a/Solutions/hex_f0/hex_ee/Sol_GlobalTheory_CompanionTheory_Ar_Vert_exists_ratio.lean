-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:08.502998+00:00
-- url     : https://prove2.me/submissions/c586a6d2-6988-4409-84a7-be1fbb9a818c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Theorems.hex_ab.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Vert_map_aeval_int
import Theorems.hex_06.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Vert_aeval_chart
import Theorems.hex_8e.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Vert_aeval_eq_zero_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution (y : (Σ k, ι k) → Ω) (hS : IsMultiHomogIdeal (mCoordIdeal y)) {a : K → ℤ} {u : Ω}
    (H : GenUnit y a u) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {A : Subring Ω}
    (hx : ∀ p : Σ k, ι k, y p / y ⟨p.1, c p.1⟩ ∈ A) (L : Type) [Field L] [CharZero L] (π : A →+* L) :
    ∃ b e : A, π b ≠ 0 ∧ π e ≠ 0 ∧ (e : Ω) = u * (∏ k, y ⟨k, c k⟩ ^ (-(a k))) * b := by
  let w : (Σ k, ι k) → A := fun p => ⟨y p / y ⟨p.1, c p.1⟩, hx p⟩
  have hval : ∀ f : MRing ι, ((aeval w f : A) : Ω) = aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) f :=
    fun f => map_aeval_int A.subtype w f
  obtain ⟨S, hS1, hS2⟩ := hS
  have hle : mCoordIdeal y ≤ RingHom.ker (aeval w : MRing ι →ₐ[ℤ] A) := by
    have hspan : Ideal.span S ≤ RingHom.ker (aeval w : MRing ι →ₐ[ℤ] A) := by
      refine Ideal.span_le.mpr fun f hf => ?_
      obtain ⟨d, hd⟩ := hS1 f hf
      have hfP : f ∈ mCoordIdeal y := hS2 ▸ Ideal.subset_span hf
      refine RingHom.mem_ker.mpr (Subtype.ext ?_)
      rw [hval, aeval_chart y c hd, aeval_eq_zero_of_mem y hfP]
      simp
    rwa [← hS2] at hspan
  let z : (Σ k, ι k) → L := fun p => π (w p)
  have hz : z ∈ ptsOver L (mCoordIdeal y) := by
    refine ⟨fun k => ⟨c k, ?_⟩, fun f hf => ?_⟩
    · have h1 : w ⟨k, c k⟩ = 1 := Subtype.ext (div_self (hc k))
      simp [z, h1]
    · have h0 : (aeval w f : A) = 0 := RingHom.mem_ker.mp (hle hf)
      rw [← map_aeval_int π w f, h0, map_zero]
  obtain ⟨v, hv0, dg, dh, g, h, hg, hh, hd, hgy, hhz, hgz⟩ := H L z hz
  refine ⟨aeval w h, aeval w g, ?_, ?_, ?_⟩
  · rw [map_aeval_int]
    exact hhz
  · rw [map_aeval_int]
    show aeval z g ≠ 0
    rw [hgz]
    exact mul_ne_zero hv0 hhz
  · rw [hval, hval, aeval_chart y c hg, aeval_chart y c hh, hgy]
    have e : ∏ k, y ⟨k, c k⟩ ^ (-(dg k : ℤ)) =
        (∏ k, y ⟨k, c k⟩ ^ (-(a k))) * ∏ k, y ⟨k, c k⟩ ^ (-(dh k : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_add₀ (hc k), hd k]
      congr 1
      ring
    rw [e]
    ring
end GlobalTheory.CompanionTheory.Ar.Vert
