-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.seg_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:18:01.342112+00:00
-- url     : https://prove2.me/submissions/ba317265-5b42-4994-bd0f-b3f98c581533

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_aeval_segForm
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_segForm_multiHomog
import Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_aeval_const_mul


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.SegreChart (segForm aeval_segForm segForm_multiHomog)
open GlobalTheory.CompanionTheory.Ar.SncRes.SegreForm (aeval_const_mul)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {F : Type} [Field F] (v : (Σ k, ι k) → F) {N : ℕ} (E : Fin (N + 1) ≃ ((k : K) → ι k))
    (c₀ : Fin (N + 1)) (h0 : (∏ k, v ⟨k, E c₀ k⟩) ≠ 0) :
    (fun j => ∏ k, v ⟨k, E j k⟩) =
      fun j => (∏ k, v ⟨k, E c₀ k⟩) * ((∏ k, v ⟨k, E j k⟩) / ∏ k, v ⟨k, E c₀ k⟩) :=
  funext fun j => (mul_div_cancel₀ _ h0).symm
end GlobalTheory.CompanionTheory.Ar.Giv
