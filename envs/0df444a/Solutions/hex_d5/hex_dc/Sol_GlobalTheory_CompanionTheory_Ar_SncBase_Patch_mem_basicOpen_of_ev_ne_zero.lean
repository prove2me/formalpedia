-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.mem_basicOpen_of_ev_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:17.098138+00:00
-- url     : https://prove2.me/submissions/fcc8f49c-f766-4762-aebf-57e39dd9bf50

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution {ξ : Sp Ω ⟶ X} (hξ : IsCptGen ξ) {D : X.Opens} (hη : genPt ξ ∈ D)
    (x : Γ(X, D)) (hx : ev ξ D hη x ≠ 0) : genPt ξ ∈ X.basicOpen x := by
  rw [Scheme.mem_basicOpen _ _ _ hη]
  obtain ⟨b, hb⟩ := hξ.bij.2 (ev ξ D hη x)⁻¹
  refine IsUnit.of_mul_eq_one b (hξ.bij.1 ?_)
  refine ((Scheme.stalkClosedPointTo ξ).hom.map_mul _ _).trans ?_
  refine Eq.trans ?_ ((Scheme.stalkClosedPointTo ξ).hom.map_one).symm
  rw [hb]
  exact mul_inv_cancel₀ hx
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
