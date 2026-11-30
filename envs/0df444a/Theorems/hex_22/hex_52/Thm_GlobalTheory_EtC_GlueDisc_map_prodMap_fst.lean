-- Prove2me | Theorems.hex_22.hex_52.Thm_GlobalTheory_EtC_GlueDisc_map_prodMap_fst
-- name    : GlobalTheory.EtC.GlueDisc.map_prodMap_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:06.760138+00:00
-- url     : https://prove2.me/theorems/225210dc-6fd3-58b9-9b55-05d1c512311c
-- title:
--   Glue Disc: map prod Map fst
-- statement:
--   The Glue Disc construction uses the map prod Map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L52-L55

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc

theorem GlobalTheory.EtC.GlueDisc.map_prodMap_fst {A A' B B' : Spc} (f : A ⟶ A') (g : B ⟶ B') {k : ℕ} {V : Scheme.{0}} (z : Sx (A ⨯ B) k V) :
    Sx.map prod.fst (Sx.map (prod.map f g) z) = Sx.map f (Sx.map prod.fst z) := by sorry
