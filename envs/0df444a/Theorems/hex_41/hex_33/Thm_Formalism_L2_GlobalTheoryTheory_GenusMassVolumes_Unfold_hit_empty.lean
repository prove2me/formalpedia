-- Prove2me | Theorems.hex_41.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_hit_empty
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.hit_empty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:10:43.718282+00:00
-- url     : https://prove2.me/theorems/4133d828-b42d-573b-aaea-199d58dd0e64
-- title:
--   Unfold: hit empty
-- statement:
--   The Unfold construction uses the hit empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L20-L29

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.hit_empty {Γ K : Subgroup G} {ι : Type*} (g : ι → G)
    (hdisj : ∀ i j (γ γ' : Γ) (k k' : K), (γ : G) * g i * k = (γ' : G) * g j * k' → i = j)
    {j : ι} (δ : Γ) (k : K) (i : ι) (hij : i ≠ j) : hit Γ K (g i) ((δ : G) * g j * k) = ∅ := by sorry
