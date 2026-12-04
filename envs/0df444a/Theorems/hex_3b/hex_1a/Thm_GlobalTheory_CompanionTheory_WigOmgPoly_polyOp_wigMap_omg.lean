-- Prove2me | Theorems.hex_3b.hex_1a.Thm_GlobalTheory_CompanionTheory_WigOmgPoly_polyOp_wigMap_omg
-- name    : GlobalTheory.CompanionTheory.WigOmgPoly.polyOp_wigMap_omg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:52:51.031093+00:00
-- url     : https://prove2.me/theorems/3b1ac136-b2d2-51be-a38a-b7306ec0f506
-- title:
--   Wig Omg Poly: poly Op wig Map omg
-- statement:
--   The Wig Omg Poly construction uses the poly Op wig Map omg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/WignerMapPolynomialOperator.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/WignerMapPolynomialOperator.lean#L11-L13

import Mathlib
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPolyDegStar
import Definitions.hex_dc.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapPolynomialOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WigOmgPoly

theorem GlobalTheory.CompanionTheory.WigOmgPoly.polyOp_wigMap_omg : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Wq' : Type) [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (π' : B.Mat k r → (Wq →L[ℂ] Wq)) (π'' : B.Mat k r → (Wq' →L[ℂ] Wq')) (d : ℕ) (A : (Fin (2 * r + k + 1) → ℂ) → (Wq' →L[ℂ] Wq)), inWb k r z → 0 < Tz k r z → inWb k r z' → 0 < Tz k r z' → GlobalTheory.WigSh.WigMap k r z' π'' π' d A → PolyOp (d * (r + 1)) (fun g : B.Mat k r => A (GlobalTheory.WigSh.omg k r z z' (g))) := by sorry
