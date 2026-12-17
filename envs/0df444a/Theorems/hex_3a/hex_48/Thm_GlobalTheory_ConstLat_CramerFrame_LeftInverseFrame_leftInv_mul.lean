-- Prove2me | Theorems.hex_3a.hex_48.Thm_GlobalTheory_ConstLat_CramerFrame_LeftInverseFrame_leftInv_mul
-- name    : GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame.leftInv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:57:26.893527+00:00
-- url     : https://prove2.me/theorems/3a489287-e2a4-591a-a8f3-b18fa5d9a023
-- title:
--   Left Inverse Frame: left Inv mul
-- statement:
--   The Left Inverse Frame construction uses the left Inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseRegularOfRegular.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseRegularOfRegular.lean#L18-L20

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_e0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegular
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {R : Type} [CommRing R] {g : ℕ}

theorem GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame.leftInv_mul (M : Matrix (Fin (g + g)) (Fin g) R) (τ : Fin g → Fin (g + g))
    (hdet : ((rowSel τ : Matrix (Fin g) (Fin (g + g)) R) ⬝ₘ M).det = 1) : leftInv M τ ⬝ₘ M = 1 := by sorry
