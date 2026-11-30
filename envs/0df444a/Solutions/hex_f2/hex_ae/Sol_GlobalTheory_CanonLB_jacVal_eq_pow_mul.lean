-- Prove2me | solution 1 for GlobalTheory.CanonLB.jacVal_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:30.850647+00:00
-- url     : https://prove2.me/submissions/d7fc6264-d409-4d00-8ab1-c6e6a7c1f978

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_ca.hex_f8.Thm_GlobalTheory_CanonLB_map_jacobian_mul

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
variable {F : Type} [CommRing F]
namespace GlobalTheory.CanonLB
theorem _root_.solution (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (i : K.bundle.ι) (j : L.ι)
    (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i) (hj : ⊤ ≤ y ⁻¹ᵁ L.U j) (h₁ : V ≤ K.bundle.U i) (h₂ : V ≤ L.U j)
    (hy : ⊤ ≤ y ⁻¹ᵁ V) (u : Γ(Y, V)) (f : Fin D → Γ(Y, V))
    (e : ∀ a, resG Y h₂ ((s a).f j) = u * f a) (hf : ∀ a, evalPt y V hy (f a) = 0) :
    K.jacVal s y i j hi hj = evalPt y V hy u ^ D * evalPt y V hy (K.jacobian i h₁ f) := by
  rw [K.jacVal_eq s y i j hi hj h₁ h₂ hy, show (fun a => resG Y h₂ ((s a).f j)) = fun a => u * f a from funext e]
  exact K.map_jacobian_mul i h₁ (evalPt y V hy) u f hf
end GlobalTheory.CanonLB
