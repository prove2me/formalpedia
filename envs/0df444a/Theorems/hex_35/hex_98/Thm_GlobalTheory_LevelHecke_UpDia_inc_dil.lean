-- Prove2me | Theorems.hex_35.hex_98.Thm_GlobalTheory_LevelHecke_UpDia_inc_dil
-- name    : GlobalTheory.LevelHecke.UpDia.inc_dil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:17.593405+00:00
-- url     : https://prove2.me/theorems/3598357b-1eae-53c8-954c-a3f96b001a64
-- title:
--   Up Dia: inc dil
-- statement:
--   The Up Dia construction uses the inc dil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardHeckeOperatorCommuteDiamond.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardHeckeOperatorCommuteDiamond.lean#L13-L31

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpDia
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]

theorem GlobalTheory.LevelHecke.UpDia.inc_dil {res : R →+* k} (hs : Function.Surjective res) {t : R} {p q : Pr R V k} (hp : p.Ok res)
    (h : Pr.Inc res t p q) {a : k} (ha : a ≠ 0) : Pr.Inc res t (p.dil a) (q.dil a) := by sorry
