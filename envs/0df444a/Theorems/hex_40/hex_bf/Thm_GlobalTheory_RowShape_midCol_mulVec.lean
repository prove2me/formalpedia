-- Prove2me | Theorems.hex_40.hex_bf.Thm_GlobalTheory_RowShape_midCol_mulVec
-- name    : GlobalTheory.RowShape.midCol_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:45.80436+00:00
-- url     : https://prove2.me/theorems/40bf86f1-014d-5768-abd2-2b6e130a2910
-- title:
--   Row Shape: mid Col mul Vec
-- statement:
--   The Row Shape construction uses the mid Col mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowMovedLatticeSplitsBesselLargeDepth.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowMovedLatticeSplitsBesselLargeDepth.lean#L161-L167

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_8b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowMovedLatticeSplitsBesselLargeDepth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RowShape
variable {D : D7}
open GlobalTheory.SeeSaw.SplitLat
variable {A B : HSp D} {c σ : ℕ} (dd : HermitianOrthogonalExtensionData A B c (-1)) (h : c = 2 * σ + 1) (l : Fin σ → D.host.E) (hl : ∀ a, l a ≠ 0)

theorem GlobalTheory.RowShape.midCol_mulVec (t : Fin (GlobalTheory.SeeSaw.Model.nLine D).rank → D.host.E) :
    (midCol dd h : Matrix (Fin B.rank) (Fin (GlobalTheory.SeeSaw.Model.nLine D).rank) D.host.E) *ᵥ t = dd.a *ᵥ Pi.single ⟨σ, by omega⟩ (t (show Fin 1 from 0)) := by sorry
