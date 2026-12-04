-- Prove2me | Theorems.hex_40.hex_1a.Thm_P2M_GlobalTheory_Decompl_hinf_fixes__root_and_res__eq_one_b52dc023129e
-- name    : P2M_GlobalTheory_Decompl_hinf_fixes__root_and_res__eq_one_b52dc023129e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:54.467489+00:00
-- url     : https://prove2.me/theorems/401aadb7-4262-5eb1-98c6-d67d4cf0262d
-- title:
--   P2 M Global Theory Decompl hinf fixes  root and res  eq one b52dc023129e: P2 M Global Theory Decompl hinf fixes  root and res  eq one b52dc023129e
-- statement:
--   The P2 M Global Theory Decompl hinf fixes  root and res  eq one b52dc023129e construction uses the P2 M Global Theory Decompl hinf fixes  root and res  eq one b52dc023129e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicTowerFixesEpsilonRootsResGammaTrivial.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicTowerFixesEpsilonRootsResGammaTrivial.lean#L25-L41

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixesEpsilonRootsResGammaTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl

theorem P2M_GlobalTheory_Decompl_hinf_fixes__root_and_res__eq_one_b52dc023129e : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l),
    (∀ g ∈ Hinf K, ∀ j : ℕ, AI.actT g (AI.εroot j) = AI.εroot j) ∧
    ∀ (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (W : Wach P K LL), ∀ g ∈ Hinf K,
      ∃ hg : g ∈ GK K, W.resΓ ⟨g, hg⟩ = 1 := by sorry

alias «GlobalTheory».«Decompl».«hinf_fixes_εroot_and_resΓ_eq_one» := P2M_GlobalTheory_Decompl_hinf_fixes__root_and_res__eq_one_b52dc023129e
