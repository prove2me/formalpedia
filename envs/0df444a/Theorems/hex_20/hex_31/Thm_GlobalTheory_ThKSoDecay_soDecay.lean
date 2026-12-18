-- Prove2me | Theorems.hex_20.hex_31.Thm_GlobalTheory_ThKSoDecay_soDecay
-- name    : GlobalTheory.ThKSoDecay.soDecay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:52.462153+00:00
-- url     : https://prove2.me/theorems/20316942-1563-5a80-95e9-3f9119792669
-- title:
--   Th KSo Decay: so Decay
-- statement:
--   The Th KSo Decay construction uses the so Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzOrbitDecay.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzOrbitDecay.lean#L50-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
import Definitions.hex_3b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReductionStatement
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
open GlobalTheory GlobalTheory.ThKSoDecay

theorem GlobalTheory.ThKSoDecay.soDecay (hP : KP) : SoDecay := by sorry
