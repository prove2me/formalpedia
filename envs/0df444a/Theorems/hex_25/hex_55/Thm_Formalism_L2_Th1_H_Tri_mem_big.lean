-- Prove2me | Theorems.hex_25.hex_55.Thm_Formalism_L2_Th1_H_Tri_mem_big
-- name    : Formalism.L2.Th1.H.Tri.mem_big
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:09.621056+00:00
-- url     : https://prove2.me/theorems/255581ee-808e-57bc-93ab-1ca43ca0bd16
-- title:
--   Tri: mem big
-- statement:
--   The Tri construction uses the mem big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleEighthProof.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleEighthProof.lean#L32-L45

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.Tri.mem_big {Λ₁ Λ₂ Λ₃ : AddSubgroup V} {p : V × V} :
    p ∈ big Λ₁ Λ₂ Λ₃ ↔ ∃ t ∈ Λ₂ ⊓ Λ₃, p.1 - t ∈ Λ₁ ⊓ Λ₃ ∧ p.2 + t ∈ Λ₁ ⊓ Λ₂ := by sorry
