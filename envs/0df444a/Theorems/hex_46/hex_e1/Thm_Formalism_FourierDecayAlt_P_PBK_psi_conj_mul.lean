-- Prove2me | Theorems.hex_46.hex_e1.Thm_Formalism_FourierDecayAlt_P_PBK_psi_conj_mul
-- name    : Formalism.FourierDecayAlt.P.PBK.psi_conj_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:55:49.408963+00:00
-- url     : https://prove2.me/theorems/46e129af-067d-4082-8327-d8ef357da9f0
-- title:
--   PBK: psi conj mul
-- statement:
--   The PBK construction uses the psi conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoSmulCocompact.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoSmulCocompact.lean#L27-L33

import Definitions.hex_23.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRealisation
import Definitions.hex_ec.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LastBlockDecay
import Definitions.hex_df.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormOfMemRootSetOne
import Definitions.hex_8b.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralPsiMoving
import Definitions.hex_c3.hex_35.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoSmulCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Formalism.FourierDecayAlt.P.PBK.psi_conj_mul (β a b : ℂ) : conj (G.psi β a) * G.psi β b = G.psi β (b - a) := by sorry
