-- Prove2me | Theorems.hex_3c.hex_54.Thm_GlobalTheory_T_congruenceLength_finset_sup_eq_sum
-- name    : GlobalTheory.T.congruenceLength_finset_sup_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:54:21.744475+00:00
-- url     : https://prove2.me/theorems/3c54a061-e9cd-5b43-902f-db10d4173ac2
-- title:
--   T: congruence Length finset sup eq sum
-- statement:
--   The T construction uses the congruence Length finset sup eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CongruenceLengthFinsetSupEqSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CongruenceLengthFinsetSupEqSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSum
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_be.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.congruenceLength_finset_sup_eq_sum : ∀ (O V ι : Type) [CommRing O] [AddCommGroup V] [Module O V] (F : Finset ι) (L G B : ι → Submodule O V), F.SupIndep (fun i => G i ⊔ B i) → (∀ i ∈ F, Disjoint (G i) (B i)) → (∀ i ∈ F, L i ≤ G i ⊔ B i) → Module.length O (↥(F.sup G ⊓ (F.sup L ⊔ F.sup B)) ⧸ (F.sup L ⊓ F.sup G).comap (F.sup G ⊓ (F.sup L ⊔ F.sup B)).subtype) = ∑ i ∈ F, Module.length O (↥(G i ⊓ (L i ⊔ B i)) ⧸ (L i ⊓ G i).comap (G i ⊓ (L i ⊔ B i)).subtype) := by sorry
