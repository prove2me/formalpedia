-- Prove2me | Theorems.hex_19.hex_a6.Thm_GlobalTheory_ModelDom_exists_normal_dominating
-- name    : GlobalTheory.ModelDom.exists_normal_dominating
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:21.569195+00:00
-- url     : https://prove2.me/theorems/19a6fd42-cf80-58cb-b6ca-f7f6631ff0ef
-- title:
--   Model Dom: exists normal dominating
-- statement:
--   The Model Dom construction uses the exists normal dominating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimLeOfIsAlgebraic.lean#L154-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimLeOfIsAlgebraic.lean#L154-L228

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ModelDom

theorem GlobalTheory.ModelDom.exists_normal_dominating (F : Type) [Field F] [NumberField F] (Y : Var F) (M M' : TrueGeo.Model Y) :
    ∃ (N : TrueGeo.Model Y) (π : N.X ⟶ M.X) (π' : N.X ⟶ M'.X), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme N.X ∧
      π ≫ M.p = N.p ∧ π' ≫ M'.p = N.p ∧ N.j ≫ π = M.j ∧ N.j ≫ π' = M'.j ∧
      (∃ U : M.X.Opens, (U : Set M.X).Nonempty ∧ IsIso (π ∣_ U)) ∧
      ∃ U : M'.X.Opens, (U : Set M'.X).Nonempty ∧ IsIso (π' ∣_ U) := by sorry
