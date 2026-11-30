-- Prove2me | Theorems.hex_40.hex_e8.Thm_GlobalTheory_CompanionTheory_TorusCh_CyclicVector_exists_ne_zero_aeval_mulVec_eq_zero
-- name    : GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_ne_zero_aeval_mulVec_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:25:56.679395+00:00
-- url     : https://prove2.me/theorems/40e8778a-9537-51cd-ada1-ff7d6607a468
-- title:
--   Cyclic Vector: exists ne zero aeval mul Vec eq zero
-- statement:
--   The Cyclic Vector construction uses the exists ne zero aeval mul Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L10-L37

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.CyclicVector

theorem GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_ne_zero_aeval_mulVec_eq_zero {K : Type} [Field K] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (p : K[X]) (hp : Irreducible p) (hd : p ∣ γ.charpoly) :
    ∃ w : Fin n → K, w ≠ 0 ∧ aeval γ p *ᵥ w = 0 := by sorry
