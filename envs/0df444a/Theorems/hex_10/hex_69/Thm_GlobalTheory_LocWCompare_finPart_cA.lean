-- Prove2me | Theorems.hex_10.hex_69.Thm_GlobalTheory_LocWCompare_finPart_cA
-- name    : GlobalTheory.LocWCompare.finPart_cA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:12:55.715881+00:00
-- url     : https://prove2.me/theorems/10693e3f-7168-5127-9347-fcc2c7f8b150
-- title:
--   Loc WCompare: fin Part c A
-- statement:
--   The Loc WCompare construction uses the fin Part c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IntegralTransport.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IntegralTransport.lean#L164-L168

import Mathlib
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_basConj_fix
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom basConj basConj_fix omTens pairAut realFac htStd IsFinK)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D}

theorem GlobalTheory.LocWCompare.finPart_cA (x : AE D) : finPart D (cA D x) = sigR (Af D.host.F) D.sp.cm.sig (finPart D x) := by sorry
