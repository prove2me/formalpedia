-- Prove2me | Theorems.hex_33.hex_1e.Thm_GlobalTheory_FlipOnto_det_ne_zero_of_isSkew
-- name    : GlobalTheory.FlipOnto.det_ne_zero_of_isSkew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:48.191891+00:00
-- url     : https://prove2.me/theorems/331ef85f-5271-5dd1-95b6-14361cbdb09d
-- title:
--   Flip Onto: det ne zero of is Skew
-- statement:
--   The Flip Onto construction uses the det ne zero of is Skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceCharacterAndTranslationCoordsSurjectiv.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceCharacterAndTranslationCoordsSurjectiv.lean#L14-L20

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_ad.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterAndTranslationCoordsSurjectiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.FlipOnto

theorem GlobalTheory.FlipOnto.det_ne_zero_of_isSkew {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {n r s : ℕ} {X : Spc F E n} (hX : X.IsSkew σ B r s) : X.J.det ≠ 0 := by sorry
