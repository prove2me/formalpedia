-- Prove2me | Theorems.hex_36.hex_d4.Thm_GlobalTheory_EtC_TrDeg_transfer_comp
-- name    : GlobalTheory.EtC.TrDeg.transfer_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:03.752291+00:00
-- url     : https://prove2.me/theorems/36d41255-dacd-53d7-bd2e-f1fddc355378
-- title:
--   Tr Deg: transfer comp
-- statement:
--   The Tr Deg construction uses the transfer comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L62-L73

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

theorem GlobalTheory.EtC.TrDeg.transfer_comp {Y X U : Scheme.{0}} {f : Y ⟶ X} {u : U ⟶ X} [Etale u] [Surjective u] {d : ℕ}
    {s : Fin d → (U ⟶ Y)} (hs : SplitBy f u s) {t : freeSch R X ⟶ freeSch R Y} (ht : IsTransfer R f t) :
    t ≫ (free R).map (yoneda.map f) = d • 𝟙 _ := by sorry
