-- Prove2me | Theorems.hex_1a.hex_f1.Thm_Formalism_FourierDecayAlt_P_PBG_eqGV_trans
-- name    : Formalism.FourierDecayAlt.P.PBG.eqGV_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:49:49.433946+00:00
-- url     : https://prove2.me/theorems/1af13253-54bd-5341-bac4-f71176600b8e
-- title:
--   PBG: eq GV trans
-- statement:
--   The PBG construction uses the eq GV trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L20-L21

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {S : Type}

theorem Formalism.FourierDecayAlt.P.PBG.eqGV_trans {x y z : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} (h₁ : EqGV x y) (h₂ : EqGV y z) : EqGV x z := by sorry
