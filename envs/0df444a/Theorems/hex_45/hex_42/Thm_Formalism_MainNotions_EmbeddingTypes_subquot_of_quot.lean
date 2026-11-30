-- Prove2me | Theorems.hex_45.hex_42.Thm_Formalism_MainNotions_EmbeddingTypes_subquot_of_quot
-- name    : Formalism.MainNotions.EmbeddingTypes.subquot_of_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:13:38.145344+00:00
-- url     : https://prove2.me/theorems/45428825-34e5-444a-a1cc-2e2d45d5c5ab
-- title:
--   Embedding Types: subquot of quot
-- statement:
--   The Embedding Types construction uses the subquot of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L201-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L201-L224

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]

theorem Formalism.MainNotions.EmbeddingTypes.subquot_of_quot {V V' : Type} [AddCommGroup V] [Module LL V] [AddCommGroup V'] [Module LL V']
    (ρ : Representation LL G V) (ρ' : Representation LL G V')
    {ι : Type} {k : ℕ} (Ms : ι → G → Matrix (Fin k) (Fin k) LL) (h : IsSubquotOfSums ρ Ms)
    (f : V →ₗ[LL] V') (hf : Function.Surjective f) (hfg : ∀ g x, f (ρ g x) = ρ' g (f x)) :
    IsSubquotOfSums ρ' Ms := by sorry
