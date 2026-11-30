-- Prove2me | Theorems.hex_35.hex_ef.Thm_Formalism_FourierDecayAlt_P_PBI_hermitian_form_anisotropic_part
-- name    : Formalism.FourierDecayAlt.P.PBI.hermitian_form_anisotropic_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:04:40.569149+00:00
-- url     : https://prove2.me/theorems/35ef6ce5-17a1-5b4e-8aaf-0254e2b24f38
-- title:
--   PBI: hermitian form anisotropic part
-- statement:
--   The PBI construction uses the hermitian form anisotropic part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L31-L34

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.hermitian_form_anisotropic_part {m : ℕ} (v w : Fin (2 * m + k + 1) → ℂ) (hv : inWb k m v) (hw : inWb k m w) :
    herm (Hpk k m) v w = herm (Hb k) (wbPart k m v) (wbPart k m w) := by sorry
