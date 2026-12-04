-- Prove2me | Theorems.hex_34.hex_08.Thm_CompanionTheory_Pf1_SegRepC_Perm_row_of_eq
-- name    : CompanionTheory.Pf1.SegRepC.Perm.row_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:37.577847+00:00
-- url     : https://prove2.me/theorems/34080577-0920-573a-9518-e533a10c0c1f
-- title:
--   Perm: row of eq
-- statement:
--   The Perm construction uses the row of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/ExistsPermOfIsSubquotientJac.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/ExistsPermOfIsSubquotientJac.lean#L51-L62

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_03.hex_5a.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_MultOne
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_02.hex_35.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_IsIrreduciblePiTensorSegTerm
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProductSingleFactorEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_c8.hex_af.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_ExistsPermOfIsSubquotientJac
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.Pf1 CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.Perm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.LocGL

theorem CompanionTheory.Pf1.SegRepC.Perm.row_of_eq {d r : ℕ} (c : Fin r → ℕ) (j₀ : Fin r) (h0 : ∀ j, j ≠ j₀ → c j = 0) (hcd : c j₀ = d)
    (f : (Σ j, Fin (c j)) ≃ Fin d) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin d) k) V) (hτs : IsSmooth τ) (hτ : τ.IsIrreducible)
    (s : ∀ j, IrrRep (GL (Fin (c j)) k)) (hs : IsSubquotient (piTensor fun j => (s j).ρ) (jac f τ)) :
    IrrGL.of (s j₀).ρ (s j₀).smooth (s j₀).irr = IrrGL.of τ hτs hτ := by sorry
