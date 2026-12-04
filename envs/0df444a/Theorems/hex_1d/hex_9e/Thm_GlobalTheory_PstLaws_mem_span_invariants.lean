-- Prove2me | Theorems.hex_1d.hex_9e.Thm_GlobalTheory_PstLaws_mem_span_invariants
-- name    : GlobalTheory.PstLaws.mem_span_invariants
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:34:04.149583+00:00
-- url     : https://prove2.me/theorems/1d9ec0fd-f692-54a8-973c-b04da24fa071
-- title:
--   Pst Laws: mem span invariants
-- statement:
--   The Pst Laws construction uses the mem span invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WdParameterMonodromyZeroIffPotentiallyCrystallin.lean#L19-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WdParameterMonodromyZeroIffPotentiallyCrystallin.lean#L19-L57

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws

theorem GlobalTheory.PstLaws.mem_span_invariants {G F D : Type*} [Group G] [Field F] [AddCommGroup D] [Module F D]
    (σ : G → F →* F) (a : G → D →+ D) (hσ1 : ∀ c, σ 1 c = c) (hσ : ∀ g h c, σ (g * h) c = σ g (σ h c))
    (ha : ∀ g h y, a (g * h) y = a g (a h y)) (hs : ∀ g c y, a g (c • y) = σ g c • a g y)
    (x : D) (S : Subgroup G) [Finite (G ⧸ S)] (hS : ∀ s ∈ S, a s x = x)
    (hF : ∀ g, (∀ c, (∀ s ∈ S, σ s c = c) → σ g c = c) → g ∈ S) :
    x ∈ Submodule.span F {y | ∀ g, a g y = y} := by sorry
