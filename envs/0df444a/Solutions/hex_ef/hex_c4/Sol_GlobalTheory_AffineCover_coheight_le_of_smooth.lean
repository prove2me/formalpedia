-- Prove2me | solution 1 for GlobalTheory.AffineCover.coheight_le_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:27.541803+00:00
-- url     : https://prove2.me/submissions/527f97ae-a6fc-45c3-b6ca-d86abd9d2a63

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_2a.hex_1d.Thm_GlobalTheory_AffineCover_ringKrullDim_le_of_quasiFinite
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) {g : ℕ}
    (hf : SmoothOfRelativeDimension g f) (x : X) : Order.coheight x ≤ g := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := hf.exists_isStandardSmoothOfRelativeDimension x
  have : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain rfl : U = ⊤ := top_le_iff.1 fun p _ => by
    rw [Subsingleton.elim p (f x)]
    exact e hx
  obtain ⟨φ, -, hφ⟩ := h.exists_etale_mvPolynomial
  let _ := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin g) Γ(Spec (CommRingCat.of K), ⊤)) Γ(X, V) := hφ
  have h₁ := ringKrullDim_le_of_quasiFinite (MvPolynomial (Fin g) Γ(Spec (CommRingCat.of K), ⊤)) Γ(X, V)
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.mapEquiv (Fin g)
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h₁
  have h₂ := (Ideal.height_le_ringKrullDim_of_isPrime (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)).trans h₁
  rw [idealHeight_eq_coheight Γ(X, V) (hV.primeIdealOf ⟨x, hx⟩),
    ← coheight_eq_of_isOpenImmersion (x := hV.primeIdealOf ⟨x, hx⟩) hV.fromSpec] at h₂
  have h₃ : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  rw [h₃] at h₂
  simp only [zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h₂
  exact_mod_cast h₂
end GlobalTheory.AffineCover
