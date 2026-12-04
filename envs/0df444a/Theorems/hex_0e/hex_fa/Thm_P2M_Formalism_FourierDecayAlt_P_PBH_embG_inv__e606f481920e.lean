-- Prove2me | Theorems.hex_0e.hex_fa.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:35.516357+00:00
-- url     : https://prove2.me/theorems/0efa6d5d-5b29-50b6-b99c-0c6adfb9183e
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH emb G inv  e606f481920e: P2 M Formalism Fourier Decay Alt P PBH emb G inv  e606f481920e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH emb G inv  e606f481920e construction uses the P2 M Formalism Fourier Decay Alt P PBH emb G inv  e606f481920e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L623-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L623-L626

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e {n ρ' : ℕ} (A : B.Mat k ρ') (hA : IsUnit A.det) : (U.embG k n ρ' A)⁻¹ = U.embG k n ρ' A⁻¹ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«embG_inv'» := P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e
