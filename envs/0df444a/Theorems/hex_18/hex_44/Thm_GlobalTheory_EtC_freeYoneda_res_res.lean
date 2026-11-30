-- Prove2me | Theorems.hex_18.hex_44.Thm_GlobalTheory_EtC_freeYoneda_res_res
-- name    : GlobalTheory.EtC.freeYoneda_res_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:51.91161+00:00
-- url     : https://prove2.me/theorems/1844aa8a-9e7c-53cd-93b7-aaf6350d5ce0
-- title:
--   Et C: free Yoneda res res
-- statement:
--   The Et C construction uses the free Yoneda res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafBiprodDescIsIsoOfResBijective.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafBiprodDescIsIsoOfResBijective.lean#L19-L22

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafBiprodDescIsIsoOfResBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.freeYoneda_res_res {F : Shv R} {W V U : Scheme.{0}} (g : W ⟶ V) (x : V ⟶ U) (s : Sec F U) :
    Sec.res g (Sec.res x s) = Sec.res (g ≫ x) s := by sorry
