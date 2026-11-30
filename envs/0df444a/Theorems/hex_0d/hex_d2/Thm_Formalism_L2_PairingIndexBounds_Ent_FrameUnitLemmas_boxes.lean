-- Prove2me | Theorems.hex_0d.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_boxes
-- name    : Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.boxes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:27:17.424501+00:00
-- url     : https://prove2.me/theorems/0dd2d4e6-8280-4a31-bf0b-3d3ac8557402
-- title:
--   Frame Unit Lemmas: boxes
-- statement:
--   The Frame Unit Lemmas construction uses the boxes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L175-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L175-L193

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.boxes (hS : XShape) (j : ℕ) (b : BX X) (i : ℕ) (hi : i ≤ X.G.P.m + 1) :
    ((∑ k : Fin (cX X j b), min (X.colHt b.1 (j + 1) b.2 k.val) i : ℕ) : ℤ) =
      ∑ a ∈ Finset.Icc 1 i, lamI (X.G.P.lam0 b.1) b.2 a + (i : ℤ) * X.w b.1 (j + 1) b.2 := by sorry
