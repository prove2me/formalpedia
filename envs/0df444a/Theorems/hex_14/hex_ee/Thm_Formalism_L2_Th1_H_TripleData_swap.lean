-- Prove2me | Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
-- name    : Formalism.L2.Th1.H.TripleData.swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:20:24.853495+00:00
-- url     : https://prove2.me/theorems/14ee28fa-c1e8-460b-a9c2-090d561dbab0
-- title:
--   Triple Data: swap
-- statement:
--   The Triple Data construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L207-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L207-L209

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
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
open Tri

theorem Formalism.L2.Th1.H.TripleData.swap {V : Type} [AddCommGroup V] [Module ℂ V] {H : Sesq V} {α : V → ℂ}
    {Λ₁ Λ₂ Λ₃ : AddSubgroup V} (h : TripleData H α Λ₁ Λ₂ Λ₃) : TripleData H α Λ₁ Λ₃ Λ₂ := by sorry
