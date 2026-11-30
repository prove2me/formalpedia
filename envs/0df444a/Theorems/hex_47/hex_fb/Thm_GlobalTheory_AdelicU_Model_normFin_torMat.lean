-- Prove2me | Theorems.hex_47.hex_fb.Thm_GlobalTheory_AdelicU_Model_normFin_torMat
-- name    : GlobalTheory.AdelicU.Model.normFin_torMat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:07.677357+00:00
-- url     : https://prove2.me/theorems/47fb1022-3fc4-528e-a284-a6413010e720
-- title:
--   Model: norm Fin tor Mat
-- statement:
--   The Model construction uses the norm Fin tor Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L55-L60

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

theorem GlobalTheory.AdelicU.Model.normFin_torMat {v : HeightOneSpectrum (𝓞 F)} (a : (Fv F v)ˣ) :
    normFin F v (torMat E a) = max ‖(a : Fv F v)‖₊ ‖(a : Fv F v)‖₊⁻¹ := by sorry
