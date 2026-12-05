-- Prove2me | Theorems.hex_08.hex_97.Thm_GlobalTheory_exists_multilinearMap_of_isotypic_commuting
-- name    : GlobalTheory.exists_multilinearMap_of_isotypic_commuting
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:50.130046+00:00
-- url     : https://prove2.me/theorems/0897e06c-1f30-58ba-9365-f3a8ef798e45
-- title:
--   Global Theory: exists multilinear Map of isotypic commuting
-- statement:
--   The Global Theory construction uses the exists multilinear Map of isotypic commuting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMultilinearMapOfIsotypicCommutingSubgroups.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMultilinearMapOfIsotypicCommutingSubgroups.lean#L10-L47

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_51.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomEndomorphismOfSpanIntertwinersStatement
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommutingEndAlgebrasCommonFixedVectorStatement
import Definitions.hex_cd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultilinearMapOfCommutingEndAlgHomStatement
import Definitions.hex_11.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultilinearMapOfIsotypicCommutingSubgroups
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory

theorem GlobalTheory.exists_multilinearMap_of_isotypic_commuting :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (H : ι → Type) [∀ v, Group (H v)] (Wv : ι → Type) [∀ v, AddCommGroup (Wv v)]
      [∀ v, Module ℂ (Wv v)] [∀ v, FiniteDimensional ℂ (Wv v)] (ρ : Representation ℂ G V)
      (s : ∀ v, H v →* G) (σ : ∀ v, Representation ℂ (H v) (Wv v)),
      Nontrivial V → (∀ v, (σ v).IsIrreducible) →
      (∀ u v, u ≠ v → ∀ a b, Commute (s u a) (s v b)) →
      (∀ v, (⨆ f : (σ v).IntertwiningMap (ρ.comp (s v)), LinearMap.range f.toLinearMap) = ⊤) →
      ∃ F : MultilinearMap ℂ Wv V, F ≠ 0 ∧ ∀ v (h : H v) (x : ∀ u, Wv u),
        ρ (s v h) (F x) = F (Function.update x v (σ v h (x v))) := by sorry
