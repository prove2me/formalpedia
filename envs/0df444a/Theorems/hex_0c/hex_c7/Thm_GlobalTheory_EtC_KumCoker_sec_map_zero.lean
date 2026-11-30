-- Prove2me | Theorems.hex_0c.hex_c7.Thm_GlobalTheory_EtC_KumCoker_sec_map_zero
-- name    : GlobalTheory.EtC.KumCoker.sec_map_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:44.52294+00:00
-- url     : https://prove2.me/theorems/0cc7c5c4-2e83-5268-bb97-9d81c1075724
-- title:
--   Kum Coker: sec map zero
-- statement:
--   The Kum Coker construction uses the sec map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerCokernelToMultiplicativeGroupBijective.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerCokernelToMultiplicativeGroupBijective.lean#L33-L34

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerCokernelToMultiplicativeGroupBijective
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumCoker

theorem GlobalTheory.EtC.KumCoker.sec_map_zero {R : Type} [CommRing R] {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (0 : F ⟶ G) x = 0 := by sorry
