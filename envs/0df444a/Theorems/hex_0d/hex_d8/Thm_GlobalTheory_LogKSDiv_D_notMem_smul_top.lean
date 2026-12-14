-- Prove2me | Theorems.hex_0d.hex_d8.Thm_GlobalTheory_LogKSDiv_D_notMem_smul_top
-- name    : GlobalTheory.LogKSDiv.D_notMem_smul_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T06:46:24.467927+00:00
-- url     : https://prove2.me/theorems/0dd8e6ae-c585-52ca-8b1c-146bf761bc02
-- title:
--   Log KSDiv: D not Mem smul top
-- statement:
--   The Log KSDiv construction uses the D not Mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldTopFormPairingRegularAtPoint.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldTopFormPairingRegularAtPoint.lean#L91-L104

import Mathlib
import Definitions.hex_6d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRestrEqGerm
import Definitions.hex_1a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameEqUnitSmulDForm
import Definitions.hex_8e.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Monomial
import Definitions.hex_de.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExtStatement
import Definitions.hex_74.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanLogDerGermsStatement
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComponentStalkRegularBoundaryIdealProdPaStatement
import Definitions.hex_bb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldTopFormPairingRegularAtPoint
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogKSDiv
open IsLocalRing

theorem GlobalTheory.LogKSDiv.D_notMem_smul_top {k A : Type} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [Algebra.FormallySmooth k (ResidueField A)] {t : A} (ht : t ∈ maximalIdeal A) (ht2 : t ∉ maximalIdeal A ^ 2) :
    KaehlerDifferential.D k A t ∉ (maximalIdeal A) • (⊤ : Submodule A Ω[A⁄k]) := by sorry
