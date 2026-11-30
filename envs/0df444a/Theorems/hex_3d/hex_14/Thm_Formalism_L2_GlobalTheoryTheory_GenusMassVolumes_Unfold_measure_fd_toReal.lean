-- Prove2me | Theorems.hex_3d.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measure_fd_toReal
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measure_fd_toReal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:46.247741+00:00
-- url     : https://prove2.me/theorems/3d14d0f5-c367-53d2-a06c-01acde52743e
-- title:
--   Unfold: measure fd to Real
-- statement:
--   The Unfold construction uses the measure fd to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L118-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L118-L136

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measure_fd_toReal {Γ K : Subgroup G} [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hK : MeasurableSet (K : Set G)) (hK1 : μ K = 1) {ι : Type*} [Fintype ι] (g : ι → G)
    (hcov : ∀ x : G, ∃ i, ∃ γ : Γ, ∃ k : K, x = (γ : G) * g i * k)
    (hdisj : ∀ i j (γ γ' : Γ) (k k' : K), (γ : G) * g i * k = (γ' : G) * g j * k' → i = j)
    (hfin : ∀ i, (stab Γ K (g i)).Finite)
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) :
    (μ 𝓕).toReal = ∑ i, ((Nat.card (stab Γ K (g i)) : ℝ))⁻¹ := by sorry
