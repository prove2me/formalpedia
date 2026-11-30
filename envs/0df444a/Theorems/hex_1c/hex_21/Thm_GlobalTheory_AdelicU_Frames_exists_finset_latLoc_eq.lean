-- Prove2me | Theorems.hex_1c.hex_21.Thm_GlobalTheory_AdelicU_Frames_exists_finset_latLoc_eq
-- name    : GlobalTheory.AdelicU.Frames.exists_finset_latLoc_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:31:49.845494+00:00
-- url     : https://prove2.me/theorems/1c21b381-58bd-5d3a-b2c5-1b065d9ad654
-- title:
--   Frames: exists finset lat Loc eq
-- statement:
--   The Frames construction uses the exists finset lat Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsLatticeFrameIsMajorantFrame.lean#L199-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsLatticeFrameIsMajorantFrame.lean#L199-L215

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.AdelicU.Frames.exists_finset_latLoc_eq (L : Submodule (𝓞 E) (Fin n → E)) [hL : Submodule.IsLattice E L] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ y, (∀ i, y i ∈ intLoc F E v) ↔ y ∈ latLoc F L v := by sorry
