-- Prove2me | Theorems.hex_2d.hex_98.Thm_GlobalTheory_EtC_CotSheaf_snd_map
-- name    : GlobalTheory.EtC.CotSheaf.snd_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:40.61249+00:00
-- url     : https://prove2.me/theorems/2d9894f7-86d6-486a-ba50-c2316cd486ba
-- title:
--   Cot Sheaf: snd map
-- statement:
--   The Cot Sheaf construction uses the snd map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSheafProjBundleCochainPresheafEtale.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSheafProjBundleCochainPresheafEtale.lean#L31-L33

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_bd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtale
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
open CupSpec
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {n : ℤ}

theorem GlobalTheory.EtC.CotSheaf.snd_map {U Y W : Scheme.{0}} {E : Spc} {p : ℕ} (y : Sx (sch.obj Y ⨯ E) p W) (g : Y ⟶ U) :
    (y.map (prod.map (sch.map g) (𝟙 E))).map prod.snd = y.map prod.snd := by sorry
