-- Prove2me | Theorems.hex_26.hex_4e.Thm_GlobalTheory_EtC_SuppSub_loc_iff
-- name    : GlobalTheory.EtC.SuppSub.loc_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:23.783558+00:00
-- url     : https://prove2.me/theorems/264ed61f-2fbd-5082-9d8d-78a118b26eb0
-- title:
--   Supp Sub: loc iff
-- statement:
--   The Supp Sub construction uses the loc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSuppSub.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSuppSub.lean#L25-L31

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppSub
variable {R : Type} [CommRing R] (Z : Scheme.{0} → Prop) (hZ : ∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V)

theorem GlobalTheory.EtC.SuppSub.loc_iff {F : Shv R} {U : Scheme.{0}} (a : Sec F U) :
    (Loc U fun V g => Z V ∨ Sec.res g a = 0) ↔ sv Z hZ a ∈ Scheme.etaleTopology U := by sorry
