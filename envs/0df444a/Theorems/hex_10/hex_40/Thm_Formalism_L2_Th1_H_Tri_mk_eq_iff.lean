-- Prove2me | Theorems.hex_10.hex_40.Thm_Formalism_L2_Th1_H_Tri_mk_eq_iff
-- name    : Formalism.L2.Th1.H.Tri.mk_eq_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:31.108034+00:00
-- url     : https://prove2.me/theorems/10401577-0baf-5e91-9608-55b67d1a5307
-- title:
--   Tri: mk eq iff
-- statement:
--   The Tri construction uses the mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L84-L89

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_f8.hex_9f.Thm_Formalism_L2_Th1_F_Ker_mk_eq_iff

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

theorem Formalism.L2.Th1.H.Tri.mk_eq_iff {Λ₁ Λ₂ Λ₃ : AddSubgroup V} (p q : pairs Λ₁ Λ₂ Λ₃) :
    (QuotientAddGroup.mk p : Quo Λ₁ Λ₂ Λ₃) = QuotientAddGroup.mk q ↔ p.1 - q.1 ∈ triv Λ₁ Λ₂ Λ₃ := by sorry
