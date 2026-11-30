-- Prove2me | Theorems.hex_41.hex_f9.Thm_GlobalTheory_AdelicU_Model_tor_mem_stabLoc
-- name    : GlobalTheory.AdelicU.Model.tor_mem_stabLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:54:37.251264+00:00
-- url     : https://prove2.me/theorems/41f9a7c3-068a-563f-9a4a-020b5c6d50c5
-- title:
--   Model: tor mem stab Loc
-- statement:
--   The Model construction uses the tor mem stab Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L74-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L74-L102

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

theorem GlobalTheory.AdelicU.Model.tor_mem_stabLoc {v : HeightOneSpectrum (𝓞 F)} (a : (Fv F v)ˣ) :
    tor σ a ∈ stabLoc σ (hyp E) (stdLattice E 2) v ↔ ‖(a : Fv F v)‖₊ = 1 := by sorry
