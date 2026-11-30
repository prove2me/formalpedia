-- Prove2me | Theorems.hex_1b.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measure_fd_eq_sum
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measure_fd_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:20:46.807595+00:00
-- url     : https://prove2.me/theorems/1b5cdc63-b153-5a2a-8b57-e1096ef1a91c
-- title:
--   Unfold: measure fd eq sum
-- statement:
--   The Unfold construction uses the measure fd eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L46-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L46-L116

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
open Classical

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measure_fd_eq_sum {Γ K : Subgroup G} [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hK : MeasurableSet (K : Set G)) {ι : Type*} [Fintype ι] (g : ι → G)
    (hcov : ∀ x : G, ∃ i, ∃ γ : Γ, ∃ k : K, x = (γ : G) * g i * k)
    (hdisj : ∀ i j (γ γ' : Γ) (k k' : K), (γ : G) * g i * k = (γ' : G) * g j * k' → i = j)
    (hfin : ∀ i, (stab Γ K (g i)).Finite)
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) :
    μ 𝓕 = ∑ i, μ K * ((Nat.card (stab Γ K (g i)) : ENNReal))⁻¹ := by sorry
