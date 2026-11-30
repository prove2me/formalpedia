-- Prove2me | solution 1 for GlobalTheory.CanonLB.isUnit_map_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:56:17.37679+00:00
-- url     : https://prove2.me/submissions/d8e2b22a-19b0-4511-b3d8-cf9cd5475ea0

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TopForm_isUnit_mk_of_formallyUnramified
import Theorems.hex_3e.hex_dc.Thm_GlobalTheory_CanonLB_jacobian_smul_om
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K K' : CanonLB p D) {L : LB Y}
  {V W : Y.Opens}
namespace GlobalTheory.CanonLB
theorem _root_.solution {R : Type*} [CommRing R] (i : K.bundle.ι) (hV : IsAffineOpen V)
    (h : V ≤ K.bundle.U i) (f : Fin D → Γ(Y, V))
    (hu : ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp (algX p V)).FormallyUnramified)
    (ψ : Γ(Y, V) →+* R) (hf : ∀ a, ψ (f a) = 0) : IsUnit (ψ (K.jacobian i h f)) := by
  have hq := isUnit_mk_of_formallyUnramified ((K.isFrame i).res hV h).gen f (K.jacobian_smul_om i hV h f) hu
  have hker : Ideal.span (Set.range f) ≤ RingHom.ker ψ :=
    Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hf a)
  exact hq.map (Ideal.Quotient.lift _ ψ fun x hx => hker hx)
end GlobalTheory.CanonLB
