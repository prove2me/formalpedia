-- Prove2me | Theorems.hex_34.hex_b2.Thm_PositivityTheory_RgUd_Prod_Pos2_sigma_facts
-- name    : PositivityTheory.RgUd.Prod.Pos2.sigma_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:23.75031+00:00
-- url     : https://prove2.me/theorems/34b22878-7e3d-51d1-8d9a-e92626370546
-- title:
--   Pos2: sigma facts
-- statement:
--   The Pos2 construction uses the sigma facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean#L349-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean#L349-L369

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle)

theorem PositivityTheory.RgUd.Prod.Pos2.sigma_facts (hT : DerivTop k) (hc : Continuous ψ) (h1 : ψ ≠ 1) {r : ℕ} (π : GRep k r) (hs : IsSmooth π.ρ)
    (hi : π.ρ.IsIrreducible) (hu : IsUnitarisable π.ρ) {h : ℕ} (T : IsTop ψ π h) (hr : 0 < r → 1 ≤ h) (hh : h ≤ r) :
    IsSmooth ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ ∧
      ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ.IsIrreducible ∧
      IsUnitarisable ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ ∧
      Nontrivial ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).V := by sorry
