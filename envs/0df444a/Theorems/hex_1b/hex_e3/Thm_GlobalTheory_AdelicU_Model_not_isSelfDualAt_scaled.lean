-- Prove2me | Theorems.hex_1b.hex_e3.Thm_GlobalTheory_AdelicU_Model_not_isSelfDualAt_scaled
-- name    : GlobalTheory.AdelicU.Model.not_isSelfDualAt_scaled
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:37.523168+00:00
-- url     : https://prove2.me/theorems/1be3366d-fbd1-5573-baa0-4ec1becf6950
-- title:
--   Model: not is Self Dual At scaled
-- statement:
--   The Model construction uses the not is Self Dual At scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L262-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L262-L285

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.AdelicU.Model.not_isSelfDualAt_scaled (v : HeightOneSpectrum (𝓞 F)) (c : F) (hc0 : c ≠ 0)
    (hc : ‖algebraMap F (Fv F v) c‖ < 1) :
    ¬ IsSelfDualAt σ (Matrix.of fun _ _ : Fin 1 => algebraMap F E c) (stdLattice E 1) v := by sorry
