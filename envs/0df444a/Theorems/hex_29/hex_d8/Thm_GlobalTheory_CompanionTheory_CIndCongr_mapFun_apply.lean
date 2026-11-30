-- Prove2me | Theorems.hex_29.hex_d8.Thm_GlobalTheory_CompanionTheory_CIndCongr_mapFun_apply
-- name    : GlobalTheory.CompanionTheory.CIndCongr.mapFun_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:59.309067+00:00
-- url     : https://prove2.me/theorems/29d805ad-1f7a-53ee-a842-866cfa56dfbd
-- title:
--   CInd Congr: map Fun apply
-- statement:
--   The CInd Congr construction uses the map Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionCongrEquiv.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionCongrEquiv.lean#L36-L38

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_48.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CIndCongr
variable {G W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.CIndCongr.mapFun_apply (H : Subgroup G) {σ : Representation ℂ H W} {σ' : Representation ℂ H W'}
    (L : W ≃ₗ[ℂ] W') (hL : ∀ (h : H) (w : W), L (σ h w) = σ' h (L w))
    (f : cIndSpace H σ) (g : G) : (mapFun H L hL f).1.1.1 g = L (f.1.1.1 g) := by sorry
