-- Prove2me | Theorems.hex_13.hex_01.Thm_GlobalTheory_EtC_TrDeg_chainMap_comp
-- name    : GlobalTheory.EtC.TrDeg.chainMap_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:31.706063+00:00
-- url     : https://prove2.me/theorems/130191a3-a14c-5ee8-a272-228968ba3851
-- title:
--   Tr Deg: chain Map comp
-- statement:
--   The Tr Deg construction uses the chain Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L18-L22

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChange
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrDeg
open GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.TrDeg.chainMap_comp {X Y Z : Scheme.{0}} (t : freeSch R X ⟶ freeSch R Y) (t' : freeSch R Y ⟶ freeSch R Z) :
    chainMap R (t ≫ t') = chainMap R t ≫ chainMap R t' := by sorry
