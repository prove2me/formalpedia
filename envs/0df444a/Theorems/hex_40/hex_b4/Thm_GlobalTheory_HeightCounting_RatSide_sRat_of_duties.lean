-- Prove2me | Theorems.hex_40.hex_b4.Thm_GlobalTheory_HeightCounting_RatSide_sRat_of_duties
-- name    : GlobalTheory.HeightCounting.RatSide.sRat_of_duties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:28:46.049344+00:00
-- url     : https://prove2.me/theorems/40b425c5-6d45-5fc6-aa0a-8a864292259c
-- title:
--   Rat Side: s Rat of duties
-- statement:
--   The Rat Side construction uses the s Rat of duties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SRatOfIsotInternal.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SRatOfIsotInternal.lean#L68-L71

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoStabChiInLL0
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsCAtState
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelCharacterEqProdSuperdiagonalSum
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHeckeAtZeroOne
import Definitions.hex_ec.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterPsiConditionStatement
import Definitions.hex_ff.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigSpanOfIsotInternal
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SRatOfIsotInternal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP
  NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting
  GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RatSide

theorem GlobalTheory.HeightCounting.RatSide.sRat_of_duties : GlobalTheory.Published.DiscreteSeriesUpqUnique → PrN → SerN →
    (AllSt fun _ _ _ _ _ _ x => Formalism.BasicNotions.Rows.IsotInternal (Dof x).what₂) →
    ∀ hL : GlobalTheory.Published.LocalLanglandsGL, SRat hL := by sorry
