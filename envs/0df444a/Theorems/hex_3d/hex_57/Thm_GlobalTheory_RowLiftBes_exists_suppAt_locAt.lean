-- Prove2me | Theorems.hex_3d.hex_57.Thm_GlobalTheory_RowLiftBes_exists_suppAt_locAt
-- name    : GlobalTheory.RowLiftBes.exists_suppAt_locAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:04:14.474514+00:00
-- url     : https://prove2.me/theorems/3d573200-517d-57b6-995c-7fa3881224c9
-- title:
--   Row Lift Bes: exists supp At loc At
-- statement:
--   The Row Lift Bes construction uses the exists supp At loc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemBesselGroupOfLocalLatticeMatrices.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemBesselGroupOfLocalLatticeMatrices.lean#L26-L34

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_3d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSubgroupOfLocalComponentsSplitPlacesStatement
import Definitions.hex_07.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemBesselGroupOfLocalMatrixGridNodeStatement
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_ae.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumBasePointUniqueAllTuples
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCmSplitPointAtPlaceOverSplit
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Definitions.hex_89.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegral
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormalFramesAndBasePointSplitPlace
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemBesselGroupOfLocalLatticeMatrices
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowLiftBes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.RowLiftBes.exists_suppAt_locAt {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (B : Frames G) (t : T)
    {w : Pl D.host.E} (ew : AE D) (hew : Formalism.L2.NTheta.IsIdemAt ew w) {j : ℕ} (hj : j ≤ D.R.m)
    (x : GL (Fin ((locGrid G t w).rank (D.R.m, j))) (Kw w)) :
    ∃ h : GA D (G.V (.grid D.R.m j)), SuppAt ew _ h ∧ GlobalTheory.RowRep.locAt B t w j hj h = x := by sorry
