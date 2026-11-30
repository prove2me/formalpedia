-- Prove2me | Theorems.hex_1c.hex_aa.Thm_Formalism_MainNotions_DIV_Inh_omAct_skew
-- name    : Formalism.MainNotions.DIV.Inh.omAct_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:36.194722+00:00
-- url     : https://prove2.me/theorems/1caae64b-a6b9-50cb-8ee8-87cf8924f685
-- title:
--   Inh: om Act skew
-- statement:
--   The Inh construction uses the om Act skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L608-L640
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L608-L640

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}

theorem Formalism.MainNotions.DIV.Inh.omAct_skew (hIP : FockIP ι) {Z : Mat (p * r + q * s) (p * s + q * r)}
    (hZ : Z ∈ upq (p * r + q * s) (p * s + q * r)) :
    IsAdj ι (omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z))
      (-(omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z))) := by sorry
