-- Prove2me | Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:44.201082+00:00
-- url     : https://prove2.me/theorems/1cfea392-0c26-5fcd-81ae-7d8b5fe61554
-- title:
--   Unfold: countable Gamma
-- statement:
--   The Unfold construction uses the countable Gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L192-L196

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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma : Countable (HFinIn (AF F) σ J) := by sorry
