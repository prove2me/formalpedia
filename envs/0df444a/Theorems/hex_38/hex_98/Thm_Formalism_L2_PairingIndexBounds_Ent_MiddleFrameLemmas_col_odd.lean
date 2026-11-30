-- Prove2me | Theorems.hex_38.hex_98.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_col_odd
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.col_odd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:41.129386+00:00
-- url     : https://prove2.me/theorems/389811a6-f7b1-5628-816d-6f390ad082a6
-- title:
--   Middle Frame Lemmas: col odd
-- statement:
--   The Middle Frame Lemmas construction uses the col odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L162-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L162-L174

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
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
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {K : Type} [Field K]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.col_odd (π : K) {n l : ℕ} (i0 : ℕ) (I : Fin l → Fin n) (J : ℕ → Fin n)
    (hJ : ∀ q : Fin l, J q.val = I q) (w : Fin n → ℕ → K) :
    (Matrix.of fun i i' : Fin l => (if (I i').val < i0 then π else 1) * w (I i') i.val).det =
      π ^ (((Finset.range l).filter fun i' => (J i').val < i0).card) *
        (Matrix.of fun i i' : Fin l => w (J i'.val) i.val).det := by sorry
