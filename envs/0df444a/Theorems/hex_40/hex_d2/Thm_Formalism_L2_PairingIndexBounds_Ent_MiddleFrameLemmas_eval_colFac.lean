-- Prove2me | Theorems.hex_40.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_eval_colFac
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.eval_colFac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:45.281984+00:00
-- url     : https://prove2.me/theorems/40d2d376-5d3e-51b6-8c9c-d269e820f570
-- title:
--   Middle Frame Lemmas: eval col Fac
-- statement:
--   The Middle Frame Lemmas construction uses the eval col Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L422-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L422-L432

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.eval_colFac (j : ℕ) (Ist : X.ColCh j) (v : X.Pl) (s : Fin (X.G.P.n' v)) (c : ℕ) (xK : X.FrI j → Kc) (d0 : X.ZA j → Kc) :
    eval d0 (map (eval₂Hom (Int.castRingHom Kc) xK) (X.colFac j Ist v s c)) =
      (Matrix.of fun i i' : Fin (X.colHt v (j + 1) s c) =>
        mulC (dM X Kc j ⟨v, s⟩ d0).transpose (xB X j xK ⟨v, s⟩) (Ist v s c i'.val) i.val).det := by sorry
