-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.specializes_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:11:55.001768+00:00
-- url     : https://prove2.me/submissions/a319c146-8cbb-4f48-86a4-08c423c67e7c

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_d5.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_mem_basicOpen_of_ev_ne_zero
import Theorems.hex_43.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_mem_asIdeal_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution {ξ : Sp Ω ⟶ X} (hξ : IsCptGen ξ) {D : X.Opens} (hD : IsAffineOpen D)
    (hη : genPt ξ ∈ D) (hinj : Function.Injective (ev ξ D hη)) (P : PrimeSpectrum Γ(X, D)) :
    genPt ξ ⤳ hD.fromSpec P := by
  have h0 : hD.primeIdealOf ⟨genPt ξ, hη⟩ ⤳ P := by
    rw [← PrimeSpectrum.le_iff_specializes]
    intro s hs
    have h1 := (mem_asIdeal_iff hD _ s).1 hs
    rw [hD.fromSpec_primeIdealOf] at h1
    by_cases h : s = 0
    · rw [h]; exact zero_mem _
    · exact absurd (mem_basicOpen_of_ev_ne_zero hξ hη s fun h' => h (hinj (by simpa using h'))) h1
  have := h0.map hD.fromSpec.continuous
  rwa [hD.fromSpec_primeIdealOf] at this
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
