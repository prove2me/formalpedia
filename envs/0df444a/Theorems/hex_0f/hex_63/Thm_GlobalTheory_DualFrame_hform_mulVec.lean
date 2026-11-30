-- Prove2me | Theorems.hex_0f.hex_63.Thm_GlobalTheory_DualFrame_hform_mulVec
-- name    : GlobalTheory.DualFrame.hform_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:34:04.885672+00:00
-- url     : https://prove2.me/theorems/0f6398d4-c347-4616-88ba-81ddfcf7baa3
-- title:
--   Dual Frame: hform mul Vec
-- statement:
--   The Dual Frame construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemDualSetOfMemSpan.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemDualSetOfMemSpan.lean#L22-L29

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualFrame
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem GlobalTheory.DualFrame.hform_mulVec {A n : Type} [CommRing A] [Fintype n] (σ : A →+* A) (J B : Matrix n n A)
    (u y : n → A) : _root_.Formalism.UG.hform σ J (B *ᵥ u) y = (fun i => σ (u i)) ⬝ᵥ ((_root_.Formalism.UG.cT σ B * J) *ᵥ y) := by sorry
