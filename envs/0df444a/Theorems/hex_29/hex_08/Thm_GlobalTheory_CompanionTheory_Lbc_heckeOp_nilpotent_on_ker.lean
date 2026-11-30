-- Prove2me | Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_Lbc_heckeOp_nilpotent_on_ker
-- name    : GlobalTheory.CompanionTheory.Lbc.heckeOp_nilpotent_on_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:14:37.997829+00:00
-- url     : https://prove2.me/theorems/29089b9d-2ad5-55e1-95d8-2ba11ca3c889
-- title:
--   Lbc: hecke Op nilpotent on ker
-- statement:
--   The Lbc construction uses the hecke Op nilpotent on ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantHeckeKernel.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantHeckeKernel.lean#L12-L78

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_2b.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDominantOneAndMul
import Definitions.hex_08.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstConditionStatement
import Definitions.hex_65.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotentStatement
import Definitions.hex_70.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedVectorZeroOfDualStatement
import Definitions.hex_ce.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantHeckeKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc

theorem GlobalTheory.CompanionTheory.Lbc.heckeOp_nilpotent_on_ker :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ t : Levi k (Bl d), IsStrictlyDominant k N J d hd t → ∀ T : Module.End ℂ (fixed π J), IsHeckeOp π J (leviEmb k (stdBlocks d hd) t) T → ∀ v : fixed π J, (Submodule.Quotient.mk (v : V) : Jacquet π (unipRad k (stdBlocks d hd))) = 0 → ∃ r : ℕ, (T ^ r) v = 0 := by sorry
