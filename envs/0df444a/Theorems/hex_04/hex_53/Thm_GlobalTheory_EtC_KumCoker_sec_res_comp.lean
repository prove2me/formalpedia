-- Prove2me | Theorems.hex_04.hex_53.Thm_GlobalTheory_EtC_KumCoker_sec_res_comp
-- name    : GlobalTheory.EtC.KumCoker.sec_res_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:48.502968+00:00
-- url     : https://prove2.me/theorems/0453ad39-05cd-59f0-af99-87588063938d
-- title:
--   Kum Coker: sec res comp
-- statement:
--   The Kum Coker construction uses the sec res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerCokernelToMultiplicativeGroupBijective.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerCokernelToMultiplicativeGroupBijective.lean#L42-L44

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

theorem GlobalTheory.EtC.KumCoker.sec_res_comp {R : Type} [CommRing R] (F : Shv R) {W V U : Scheme.{0}} (h : W ⟶ V) (g : V ⟶ U) (x : Sec F U) :
    Sec.res h (Sec.res g x) = Sec.res (h ≫ g) x := by sorry
