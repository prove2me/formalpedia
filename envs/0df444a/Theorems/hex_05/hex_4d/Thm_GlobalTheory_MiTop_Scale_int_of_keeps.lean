-- Prove2me | Theorems.hex_05.hex_4d.Thm_GlobalTheory_MiTop_Scale_int_of_keeps
-- name    : GlobalTheory.MiTop.Scale.int_of_keeps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:11.295071+00:00
-- url     : https://prove2.me/theorems/054d882a-aaeb-5bf2-8952-fa87660c9730
-- title:
--   Scale: int of keeps
-- statement:
--   The Scale construction uses the int of keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L26-L41

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}

theorem GlobalTheory.MiTop.Scale.int_of_keeps {S : HSp D} {L : Lat S} (hL : IsSelfDualC S L) (hr : 0 < S.rank) {x : Pl D} {t : AE D}
    (h : ∀ y ∈ latV S L (· = x), t • y ∈ latV S L (· = x)) : t * idem D (· = x) ∈ intAt D (· = x) := by sorry
