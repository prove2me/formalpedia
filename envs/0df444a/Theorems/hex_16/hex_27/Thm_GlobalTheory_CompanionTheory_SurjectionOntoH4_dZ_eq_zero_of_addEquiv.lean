-- Prove2me | Theorems.hex_16.hex_27.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_dZ_eq_zero_of_addEquiv
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.dZ_eq_zero_of_addEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:36.758034+00:00
-- url     : https://prove2.me/theorems/1627f773-c348-58c2-a329-c3d020fc8135
-- title:
--   Surjection Onto H4: d Z eq zero of add Equiv
-- statement:
--   The Surjection Onto H4 construction uses the d Z eq zero of add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExPOfCompatibleEquiv.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExPOfCompatibleEquiv.lean#L17-L27

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_46.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.dZ_eq_zero_of_addEquiv {ι : Type} [DecidableEq ι] (M N : Finset ι → Type) [∀ S, AddCommGroup (M S)]
    [∀ S, AddCommGroup (N S)] (r : ∀ {S T : Finset ι}, S ⊆ T → M S → M T)
    (r' : ∀ {S T : Finset ι}, S ⊆ T → N S → N T) (e : ∀ S, M S ≃+ N S)
    (hn : ∀ {S T : Finset ι} (h : S ⊆ T) x, e T (r h x) = r' h (e S x)) (m : ℕ)
    (c : ∀ i : Fin (m + 1) → ι, N (ent i)) (hc : dZ N r' m c = 0) :
    dZ M r m (fun i => (e _).symm (c i)) = 0 := by sorry
