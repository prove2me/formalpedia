-- Prove2me | Theorems.hex_07.hex_5c.Thm_GlobalTheory_AdelicU_Model_stabLoc_ne_top
-- name    : GlobalTheory.AdelicU.Model.stabLoc_ne_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:41.897693+00:00
-- url     : https://prove2.me/theorems/075c72f5-bc95-5367-9496-fb8a2175422a
-- title:
--   Model: stab Loc ne top
-- statement:
--   The Model construction uses the stab Loc ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L109-L112

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.AdelicU.Model.stabLoc_ne_top (v : HeightOneSpectrum (𝓞 F)) : stabLoc σ (hyp E) (stdLattice E 2) v ≠ ⊤ := by sorry
