-- Prove2me | Theorems.hex_34.hex_f1.Thm_GlobalTheory_T_isFlagUnipotent_realPlace_iff_frame_unipotentRadical
-- name    : GlobalTheory.T.isFlagUnipotent_realPlace_iff_frame_unipotentRadical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:20:47.13829+00:00
-- url     : https://prove2.me/theorems/34f1c2ed-71c9-5b14-8677-4bc45e04b331
-- title:
--   T: is Flag Unipotent real Place iff frame unipotent Radical
-- statement:
--   The T construction uses the is Flag Unipotent real Place iff frame unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadicalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadicalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentRealPlaceIffFrameUnipotentRadical
import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
import Definitions.hex_87.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentRealPlaceIffFrameUnipotentRadicalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFlagUnipotent_realPlace_iff_frame_unipotentRadical : ∀ (I : Formalism.MainNotions.S.AutInst) (v : InfinitePlace I.F) {ρ : ℕ} (x : Fin ρ → Fin I.n → I.E) (c : Fin ρ → I.E) (z : Fin I.n → I.E), (∀ a, c a ≠ 0) → (∀ a, Formalism.UG.hform (starRingEnd I.E) I.J (x a) z = 0) → ∀ (N : Matrix (Fin I.n) (Fin I.n) ℂ), GlobalTheory.BesselChar.Unip ((Matrix.of fun k a => c a * x a k).map (I.φ v)) ((Formalism.UG.cT (starRingEnd I.E) (Matrix.of fun k a => c a * x a k) * I.J).map (I.φ v)) N ↔ Formalism.L2.SG.HidaSetting.InN (I.ε v) (fun a => Formalism.L2.SG.HidaSetting.rv I v (x a)) (Formalism.L2.SG.HidaSetting.rv I v z) ((I.P v)⁻¹ * N * I.P v) := by sorry
