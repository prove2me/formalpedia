-- Prove2me | solution 1 for GlobalTheory.TuplePoint.isClosedImmersion_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:23.103462+00:00
-- url     : https://prove2.me/submissions/a0dedc0a-f3ab-4f7b-894b-462883454a15

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution (φ : X ⟶ Y) (hcl : IsClosed (Set.range φ)) {ι : Type}
    (V : ι → Y.Opens) (hV : ∀ a, IsAffineOpen (V a)) (hU : ∀ a, IsAffineOpen (φ ⁻¹ᵁ V a))
    (hs : ∀ a, Function.Surjective (φ.app (V a)).hom) (hc : ⨆ a, φ ⁻¹ᵁ V a = ⊤) :
    IsClosedImmersion φ := by
  let W : Option ι → Y.Opens := fun a => a.elim ⟨(Set.range φ)ᶜ, hcl.isOpen_compl⟩ V
  have hW : iSup W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hy : y ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := hy
      have hx : x ∈ ⨆ a, φ ⁻¹ᵁ V a := by rw [hc]; trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨some a, ha⟩
    · exact ⟨none, hy⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top W hW fun a => ?_
  cases a with
  | none =>
    have : IsEmpty (φ ⁻¹ᵁ W none).toScheme := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
    infer_instance
  | some a =>
    have : IsAffine (V a).toScheme := hV a
    have : IsAffine (φ ⁻¹ᵁ V a).toScheme := hU a
    show IsClosedImmersion (φ ∣_ V a)
    apply IsClosedImmersion.of_surjective_of_isAffine
    rw [morphismRestrict_appTop]
    have key : ∀ Z (_ : Z = V a), Function.Surjective (φ.app Z).hom := by
      rintro _ rfl
      exact hs a
    exact (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage φ (V a) ⊤)).op)).2.comp
        (key _ (V a).ι_image_top)
end GlobalTheory.TuplePoint
