-- Prove2me | Theorems.hex_11.hex_8c.Thm_GlobalTheory_BigInt_norm_le_one_of_root
-- name    : GlobalTheory.BigInt.norm_le_one_of_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:57.931394+00:00
-- url     : https://prove2.me/theorems/118c2181-3d8c-5686-beb6-929807cc3831
-- title:
--   Big Int: norm le one of root
-- statement:
--   The Big Int construction uses the norm le one of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L16-L24

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Theorems.hex_27.hex_97.Thm_GlobalTheory_NormEvalSubBound_norm_le_one_of_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.BigInt.norm_le_one_of_root {R : Type} [CommRing R] (f : R →+* C) (hf : ∀ r, ‖f r‖ ≤ 1) {q : R[X]}
    (hq : q.Monic) {x : C} (hx : q.eval₂ f x = 0) : ‖x‖ ≤ 1 := by sorry
