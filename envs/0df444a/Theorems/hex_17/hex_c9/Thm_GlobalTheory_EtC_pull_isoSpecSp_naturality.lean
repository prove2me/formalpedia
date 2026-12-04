-- Prove2me | Theorems.hex_17.hex_c9.Thm_GlobalTheory_EtC_pull_isoSpecSp_naturality
-- name    : GlobalTheory.EtC.pull_isoSpecSp_naturality
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:43:09.791517+00:00
-- url     : https://prove2.me/theorems/17c9c51b-972a-5d4e-9b1b-4f760dfb6f6a
-- title:
--   Et C: pull iso Spec Sp naturality
-- statement:
--   The Et C construction uses the pull iso Spec Sp naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimit.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimit.lean#L24-L27

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFilteredColimitRingsFinitaryStatement
import Definitions.hex_95.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.pull_isoSpecSp_naturality (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (z : H R (sp Γ(Y, ⊤)) F n) :
    pull R (sch.map f) F n (pull R (isoSpecSp Y) F n z) = pull R (isoSpecSp X) F n (pull R (spMap f.appTop.hom) F n z) := by sorry
