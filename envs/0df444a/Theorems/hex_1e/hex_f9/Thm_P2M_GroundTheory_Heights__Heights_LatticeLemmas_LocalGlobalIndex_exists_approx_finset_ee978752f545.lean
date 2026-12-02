-- Prove2me | Theorems.hex_1e.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:27:40.840617+00:00
-- url     : https://prove2.me/theorems/1ef9e021-3eaa-58e3-ab16-68188868b938
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists approx finset ee978752f545: P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists approx finset ee97
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists approx finset ee978752f545 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists approx finset ee978752f545 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L19-L45

import Mathlib
import Definitions.hex_1b.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsLocalGlobalIndex
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_c0.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalGlobalIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545 (T : Finset (HeightOneSpectrum (𝓞 K))) (N : 𝓞 K) (hN : N ≠ 0)
    (r : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K)
    (hr : ∀ v ∈ T, r v ∈ v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, ∀ v ∈ T, ∃ o ∈ v.adicCompletionIntegers K,
      algebraMap K (v.adicCompletion K) (a : K) - r v =
        algebraMap K (v.adicCompletion K) (N : K) * o := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LocalGlobalIndex».«exists_approx_finset» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545
