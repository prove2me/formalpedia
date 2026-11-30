-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.basis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:19:03.99813+00:00
-- url     : https://prove2.me/submissions/8488e666-0156-49ea-b0b6-2f52a8bf12fa

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_d5.hex_ae.Thm_GlobalTheory_OneBasis_TraitDescent_lin_iff_sum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ) {R R' : Type} [CommRing R] [CommRing R']
variable {G L N} (hL : L.IsLB)
include hL
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution {χ : Sp R ⟶ Z} {n : ℕ} (b : Fin n → Sc G L N χ) :
    BasisAlong G L N (𝟙 (Over.mk χ)) b ↔ ∀ t : Sc G L N χ, ∃! c : Fin n → R, t = ∑ i, c i • b i := by
  refine forall_congr' fun t => ?_
  let e : R ≃ Γ(Sp R, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.toEquiv
  refine ((Equiv.piCongrRight fun _ : Fin n => e).existsUnique_congr fun c => ?_).symm
  exact (lin_iff_sum hL (𝟙 _) b b (fun i y J _ => by rw [id_whiskerRight]; rfl) c t).symm
end GlobalTheory.OneBasis.TraitDescent
