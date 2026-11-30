-- Prove2me | Theorems.hex_0e.hex_78.Thm_GlobalTheory_EtC_TrDeg_splitBy_of_iso
-- name    : GlobalTheory.EtC.TrDeg.splitBy_of_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:54.960084+00:00
-- url     : https://prove2.me/theorems/0e784896-04da-56df-9d0b-18a7915d1579
-- title:
--   Tr Deg: split By of iso
-- statement:
--   The Tr Deg construction uses the split By of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L75-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L75-L89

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

theorem GlobalTheory.EtC.TrDeg.splitBy_of_iso {Y X U : Scheme.{0}} (f : Y ⟶ X) (u : U ⟶ X) {d : ℕ}
    (e : ∐ (fun _ : Fin d => U) ≅ pullback f u) (he : e.hom ≫ pullback.snd f u = Limits.Sigma.desc (fun _ => 𝟙 U)) :
    SplitBy f u (fun j => Sigma.ι (fun _ : Fin d => U) j ≫ e.hom ≫ pullback.fst f u) := by sorry
