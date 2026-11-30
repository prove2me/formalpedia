-- Prove2me | Theorems.hex_43.hex_a8.Thm_GlobalTheory_AdelicU_Model_absFin_normalised
-- name    : GlobalTheory.AdelicU.Model.absFin_normalised
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:15:37.235131+00:00
-- url     : https://prove2.me/theorems/43a8d2b1-35fd-504d-a19a-1003e2701f20
-- title:
--   Model: abs Fin normalised
-- statement:
--   The Model construction uses the abs Fin normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L252-L256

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

theorem GlobalTheory.AdelicU.Model.absFin_normalised (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) :
    absFin F v (a ⊗ₜ[F] (1 : E)) =
      WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (Valued.v a) := by sorry
