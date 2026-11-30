-- Prove2me | Theorems.hex_23.hex_ca.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_z_odd
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.z_odd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:52.34613+00:00
-- url     : https://prove2.me/theorems/23cabb90-53ea-5d13-9305-2f5e503a2355
-- title:
--   Middle Frame Lemmas: z odd
-- statement:
--   The Middle Frame Lemmas construction uses the z odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L249-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L249-L256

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
variable {K : Type*} [CommRing K] {n n' : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.z_odd (Γ Γi : Matrix (Fin n) (Fin n) K) (Γ' Γ'i Di : Matrix (Fin n') (Fin n') K) (h1 : Γi * Γ = 1) (h2 : Γ'i * Γ' = 1)
    (d0 : Matrix (Fin n) (Fin n') K) (x : Fin n → ℕ → K) :
    mulC (Di * Γ'i) (mulC (Γi.transpose * d0 * Γ'.transpose).transpose (mulC Γ x)) = mulC Di (mulC d0.transpose x) := by sorry
