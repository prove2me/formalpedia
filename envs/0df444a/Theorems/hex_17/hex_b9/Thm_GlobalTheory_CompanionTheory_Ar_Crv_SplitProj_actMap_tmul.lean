-- Prove2me | Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_actMap_tmul
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.actMap_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:25:16.075389+00:00
-- url     : https://prove2.me/theorems/17b90d96-e37a-5d38-9110-b8794312df08
-- title:
--   Split Proj: act Map tmul
-- statement:
--   The Split Proj construction uses the act Map tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenProjectorsSplitAction.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenProjectorsSplitAction.lean#L40-L44

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv

theorem GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.actMap_tmul {K V O k : Type} [Field K] [AddCommGroup V] [Module K V] [CommRing O] [Field k]
    [Algebra k K] (ρ : O →+* Module.End K V) (c : k) (a : O) :
    actMap ρ (c ⊗ₜ[ℤ] a) = algebraMap k K c • ρ a := by sorry
