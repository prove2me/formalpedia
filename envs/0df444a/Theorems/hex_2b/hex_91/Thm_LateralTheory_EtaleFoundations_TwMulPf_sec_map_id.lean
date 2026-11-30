-- Prove2me | Theorems.hex_2b.hex_91.Thm_LateralTheory_EtaleFoundations_TwMulPf_sec_map_id
-- name    : LateralTheory.EtaleFoundations.TwMulPf.sec_map_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:28.556946+00:00
-- url     : https://prove2.me/theorems/2b911fb9-eecb-5341-8d5a-9b89d906506c
-- title:
--   Tw Mul Pf: sec map id
-- statement:
--   The Tw Mul Pf construction uses the sec map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L21-L22

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_dd.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSingletonTensorGenMul
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TwMulPf.sec_map_id {F : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (𝟙 F) x = x := by sorry
