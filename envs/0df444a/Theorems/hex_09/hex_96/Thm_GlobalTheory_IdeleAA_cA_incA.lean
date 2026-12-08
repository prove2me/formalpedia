-- Prove2me | Theorems.hex_09.hex_96.Thm_GlobalTheory_IdeleAA_cA_incA
-- name    : GlobalTheory.IdeleAA.cA_incA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T05:46:57.352711+00:00
-- url     : https://prove2.me/theorems/0996c783-41bb-55d9-9a4f-ca9a1a65c2f1
-- title:
--   Idele AA: c A inc A
-- statement:
--   The Idele AA construction uses the c A inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinitePartTraceCharacterIdempotentInverseDiffere.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinitePartTraceCharacterIdempotentInverseDiffere.lean#L81-L84

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_SelfDualAt_algebraMap_placeIdempotent_mul
import Theorems.hex_80.hex_4e.Thm_GlobalTheory_SelfDualAt_cA_alg
import Theorems.hex_59.hex_58.Thm_GlobalTheory_SelfDualAt_evalV_indP
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open Classical
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
variable {D : D7}

theorem GlobalTheory.IdeleAA.cA_incA (t : D.host.E) : cA D (incA D t) = incA D (D.host.conj t) := by sorry
