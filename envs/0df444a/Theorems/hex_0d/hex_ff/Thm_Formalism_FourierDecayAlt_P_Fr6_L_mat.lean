-- Prove2me | Theorems.hex_0d.hex_ff.Thm_Formalism_FourierDecayAlt_P_Fr6_L_mat
-- name    : Formalism.FourierDecayAlt.P.Fr6.L_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:32.105564+00:00
-- url     : https://prove2.me/theorems/0dff9598-faaa-472e-805d-e6ec27d36e8b
-- title:
--   Fr6: L mat
-- statement:
--   The Fr6 construction uses the L mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L135-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L135-L165

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {B : Type} [Ring B] [Algebra ℂ B]

theorem Formalism.FourierDecayAlt.P.Fr6.L_mat (D : ℂ) (hD : D ≠ 0) (hD1 : D - 1 ≠ 0)
    (zi zbi G β κ lam l0 ea e dd t xa xai la l η F τ s T : B)
    (hl0 : l0 = lam - D • β) (he : e = ea + D • dd) (hla : la = lam + κ * ea) (hl : l = l0 + κ * e)
    (hη : η = -β + κ * dd)
    (hτ : F * τ = T * F) (hs : F * s = T * l * F)
    (hTzi : T * zi = zi * T) (hTw : T * (zbi * G) = zbi * G * T)
    (c1 : la * T = T * (la + η)) (c3 : (l + η) * la = (la + η) * l) (hconj : xai * e * xa = e + dd)
    (hlzi : lam * zi = zi * lam + zi * zi) (hβzi : β * zi = zi * β) (hκzi : κ * zi = zi * κ)
    (heazi : ea * zi = zi * ea) (hddzi : dd * zi = zi * dd) (htzi : t * zi = zi * t)
    (hκw : κ * (zbi * G) = zi) (hz : zi + κ * t = β)
    (hlw : lam * (zbi * G) = zbi * G * (lam - β)) (hβw : β * (zbi * G) = zbi * G * β)
    (hκw' : κ * (zbi * G) = zbi * G * κ) (heaw : ea * (zbi * G) = zbi * G * ea)
    (hddw : dd * (zbi * G) = zbi * G * dd) :
    (!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) *
        (!![F, 0; 0, F] * ((D - 1)⁻¹ • !![(D - 1) • s, -τ; 0, D • s])) =
      !![T, 0; 0, T] * (!![(D / (D - 1)) • 1, 0; 0, 1] *
        (!![l0 + κ * (e - dd + t), κ * (-(D⁻¹ • 1)); 0, l0 + κ * (xai * e * xa)] *
        ((!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) * !![F, 0; 0, F]))) := by sorry
