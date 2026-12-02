-- Prove2me | Theorems.hex_2a.hex_4b.Thm_GlobalTheory_PartUnitary_part_frobEig_norm_o
-- name    : GlobalTheory.PartUnitary.part_frobEig_norm_o
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:02.974243+00:00
-- url     : https://prove2.me/theorems/2a4bcb62-79df-59da-8c39-486841e180aa
-- title:
--   Part Unitary: part frob Eig norm o
-- statement:
--   The Part Unitary construction uses the part frob Eig norm o property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/PartFrobEigNormO.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/PartFrobEigNormO.lean#L7-L55

import Definitions.hex_13.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedFrobeniusEigenUnit
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong
import Definitions.hex_73.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_PartFrobEigNormO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PartUnitary

theorem GlobalTheory.PartUnitary.part_frobEig_norm_o : ∀ (D : D7), SumRepresentations.tie0 D → SumRepresentations.adm7 D → ∀ (i : D.nd.Loc) (P : D.naut.AV i)
    (Pa : List (Part D.naut.CG)), IsBCV D.nd D.naut i P Pa → ∀ p ∈ Pa, ∀ w : PlE D.host,
    D.naut.unr (D.naut.locG p.π w) → ∀ α ∈ D.naut.frobEig (D.naut.locG p.π w), UpperTheory.GalN.OpenB (Formalism.ConjugateSelfDual.normV w) α ∧ (p.a = 1 → ‖α‖ = 1) := by sorry
