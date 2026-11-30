-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:36.457917+00:00
-- url     : https://prove2.me/submissions/1ea73470-47c1-41fd-b559-c853048f80f6

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnit
import Theorems.hex_98.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_ratEval_C
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
variable {Ω : Type} [Field Ω] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
theorem _root_.solution [Algebra ℚ Ω] (x : Fin (N + 1) → Ω) {c : Fin (N + 1)} (hc : x c ≠ 0) {a : Ω}
    (ha : a ∈ chartQ x c) :
    ∃ (m d : ℕ) (H : MRing (fun _ : Unit => Fin (N + 1))),
      m ≠ 0 ∧ H.IsHomogeneous d ∧ ratEval x c H = m * a := by
  haveI : CharZero Ω := algebraRat.charZero Ω
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    exact ⟨1, 1, MvPolynomial.X ⟨(), j⟩, one_ne_zero, MvPolynomial.isHomogeneous_X _ _, by simp⟩
  | algebraMap r =>
    refine ⟨r.den, 0, MvPolynomial.C r.num, r.den_nz, MvPolynomial.isHomogeneous_C _ _, ?_⟩
    have hd : (r.den : Ω) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    rw [eq_ratCast (algebraMap ℚ Ω) r, Rat.cast_def]
    rw [ratEval_C]
    field_simp
  | add a b _ _ ha hb =>
    obtain ⟨m₁, d₁, H₁, hm₁, hH₁, hv₁⟩ := ha
    obtain ⟨m₂, d₂, H₂, hm₂, hH₂, hv₂⟩ := hb
    have hX : (MvPolynomial.X ⟨(), c⟩ : MRing (fun _ : Unit => Fin (N + 1))).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    refine ⟨m₁ * m₂, d₁ + d₂,
      MvPolynomial.C (m₂ : ℤ) * H₁ * MvPolynomial.X ⟨(), c⟩ ^ d₂ +
        MvPolynomial.C (m₁ : ℤ) * H₂ * MvPolynomial.X ⟨(), c⟩ ^ d₁,
      mul_ne_zero hm₁ hm₂, ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · simpa using ((MvPolynomial.isHomogeneous_C _ (m₂ : ℤ)).mul hH₁).mul (hX.pow d₂)
      · simpa [add_comm] using ((MvPolynomial.isHomogeneous_C _ (m₁ : ℤ)).mul hH₂).mul (hX.pow d₁)
    · simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, ratEval_C, hv₁, hv₂, div_self hc]
      push_cast
      ring
  | mul a b _ _ ha hb =>
    obtain ⟨m₁, d₁, H₁, hm₁, hH₁, hv₁⟩ := ha
    obtain ⟨m₂, d₂, H₂, hm₂, hH₂, hv₂⟩ := hb
    refine ⟨m₁ * m₂, d₁ + d₂, H₁ * H₂, mul_ne_zero hm₁ hm₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, hv₁, hv₂]
    push_cast
    ring
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
