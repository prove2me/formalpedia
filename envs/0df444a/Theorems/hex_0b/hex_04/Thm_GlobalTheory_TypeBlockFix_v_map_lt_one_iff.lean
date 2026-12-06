-- Prove2me | Theorems.hex_0b.hex_04.Thm_GlobalTheory_TypeBlockFix_v_map_lt_one_iff
-- name    : GlobalTheory.TypeBlockFix.v_map_lt_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:00:24.947065+00:00
-- url     : https://prove2.me/theorems/0b04bd6c-41c9-5c1f-977e-52fd390990ed
-- title:
--   Type Block Fix: v map lt one iff
-- statement:
--   The Type Block Fix construction uses the v map lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceCompletionIsoTame.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceCompletionIsoTame.lean#L21-L30

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ValuationLtOneIffNormLtOnePadicCmCompletion
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.TypeBlockFix
variable {F : Type} [Field F] [NumberField F] {F' : Type} [Field F'] [NumberField F']

theorem GlobalTheory.TypeBlockFix.v_map_lt_one_iff (p : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 F'))
    (c : p.adicCompletion F ≃+* q.adicCompletion F') (hc : Continuous c) (y : p.adicCompletion F) :
    Valued.v (c y) < 1 ↔ Valued.v y < 1 := by sorry
