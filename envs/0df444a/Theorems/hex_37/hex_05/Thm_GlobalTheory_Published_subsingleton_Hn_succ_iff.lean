-- Prove2me | Theorems.hex_37.hex_05.Thm_GlobalTheory_Published_subsingleton_Hn_succ_iff
-- name    : GlobalTheory.Published.subsingleton_Hn_succ_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:13:58.511803+00:00
-- url     : https://prove2.me/theorems/3705c813-e952-4063-8946-f86222682d1a
-- title:
--   Published: subsingleton Hn succ iff
-- statement:
--   The Published construction uses the subsingleton Hn succ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CohDimTwoLocalOfLocalFiniteness.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CohDimTwoLocalOfLocalFiniteness.lean#L33-L43

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.Published
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]

theorem GlobalTheory.Published.subsingleton_Hn_succ_iff {R : Type*} [CommRing R] [Module R M] [ContinuousConstSMul R M]
    (rho : Representation R Γ M) (n : ℕ) :
    Subsingleton (Hn rho (n + 1)) ↔
      ∀ f : (Fin (n + 1) → Γ) → M, Continuous f → dn rho (n + 1) f = 0 →
        ∃ c : (Fin n → Γ) → M, Continuous c ∧ dn rho n c = f := by sorry
