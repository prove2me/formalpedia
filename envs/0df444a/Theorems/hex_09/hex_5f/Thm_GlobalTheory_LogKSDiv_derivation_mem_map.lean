-- Prove2me | Theorems.hex_09.hex_5f.Thm_GlobalTheory_LogKSDiv_derivation_mem_map
-- name    : GlobalTheory.LogKSDiv.derivation_mem_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:44:50.262285+00:00
-- url     : https://prove2.me/theorems/095fba05-6aeb-5dc1-bee8-ddcf3aa60b03
-- title:
--   Log KSDiv: derivation mem map
-- statement:
--   The Log KSDiv construction uses the derivation mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldTopFormPairingRegularAtPoint.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldTopFormPairingRegularAtPoint.lean#L106-L118

import Mathlib
import Definitions.hex_6d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRestrEqGerm
import Definitions.hex_1a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameEqUnitSmulDForm
import Definitions.hex_8e.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Monomial
import Definitions.hex_de.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExtStatement
import Definitions.hex_74.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanLogDerGermsStatement
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComponentStalkRegularBoundaryIdealProdPaStatement
import Definitions.hex_bb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldTopFormPairingRegularAtPoint
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.LogKSDiv.derivation_mem_map {k R A : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k A] (φ : R →+* A)
    (I : Ideal R) (d : R → R) (hd : ∀ r ∈ I, d r ∈ I) (δ : Derivation k A A) (hδ : ∀ r, δ (φ r) = φ (d r))
    {a : A} (ha : a ∈ I.map φ) : δ a ∈ I.map φ := by sorry
