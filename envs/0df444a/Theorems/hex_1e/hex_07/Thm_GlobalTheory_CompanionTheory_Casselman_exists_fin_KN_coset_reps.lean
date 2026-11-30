-- Prove2me | Theorems.hex_1e.hex_07.Thm_GlobalTheory_CompanionTheory_Casselman_exists_fin_KN_coset_reps
-- name    : GlobalTheory.CompanionTheory.Casselman.exists_fin_KN_coset_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:29.70635+00:00
-- url     : https://prove2.me/theorems/1e072fc3-d9ce-58b9-885f-9a7dfaf83aaf
-- title:
--   Casselman: exists fin KN coset reps
-- statement:
--   The Casselman construction uses the exists fin KN coset reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantIwahoriCosetReps.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantIwahoriCosetReps.lean#L11-L25

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_67.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterConjIsOpen
import Definitions.hex_2d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetReps
import Definitions.hex_68.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemKNInvMulMemInfMapConj
import Definitions.hex_3c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetReps
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casselman

theorem GlobalTheory.CompanionTheory.Casselman.exists_fin_KN_coset_reps
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)) :
    IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) →
    HasIwahoriFact k N J d hd → (∀ a, 0 < d a) →
    ∀ t : Levi k (Bl d), IsDominant k N J d hd t → ∃ r : ℕ, 0 < r ∧
      ∃ x : Fin r → GL (Fin N) k, (∀ i, x i ∈ KN k N J d hd) ∧
        ∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈
          J ⊓ J.map (MulAut.conj (leviEmb k (stdBlocks d hd) t)).toMonoidHom := by sorry
