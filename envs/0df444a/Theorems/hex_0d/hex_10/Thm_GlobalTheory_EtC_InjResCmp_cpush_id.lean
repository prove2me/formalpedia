-- Prove2me | Theorems.hex_0d.hex_10.Thm_GlobalTheory_EtC_InjResCmp_cpush_id
-- name    : GlobalTheory.EtC.InjResCmp.cpush_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:07.361316+00:00
-- url     : https://prove2.me/theorems/0d101696-ddc0-52e3-a39b-d5d2922bd266
-- title:
--   Inj Res Cmp: cpush id
-- statement:
--   The Inj Res Cmp construction uses the cpush id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L10-L13

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjResCmp
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.InjResCmp.cpush_id (K I : Cx R) (n : ℤ) (x : CohomologyClass K I n) : cpush K (𝟙 I) n x = x := by sorry
