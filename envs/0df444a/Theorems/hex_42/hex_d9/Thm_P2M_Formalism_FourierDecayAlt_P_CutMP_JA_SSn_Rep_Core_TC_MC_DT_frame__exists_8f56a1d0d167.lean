-- Prove2me | Theorems.hex_42.hex_d9.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_frame__exists_8f56a1d0d167
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_frame__exists_8f56a1d0d167
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:25:48.615985+00:00
-- url     : https://prove2.me/theorems/42d9eb36-9b4a-5274-8478-3d7943c126eb
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC MC DT frame  exists 8f56a1d0d167: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC MC DT frame  exists 8f56a1d0d167
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC MC DT frame  exists 8f56a1d0d167 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC MC DT frame  exists 8f56a1d0d167 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDatumTransitPt.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDatumTransitPt.lean#L147-L151

import Definitions.hex_99.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitFam
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_77.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitPt
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
noncomputable section
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_frame__exists_8f56a1d0d167 (hk : 2 ≤ k) (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    (hsec : IsSection k r z z' μsec) {ζ : ℂ} (hζ : Tz k r z * Tz k r z' < Complex.normSq ζ) :
    ∃ Fr : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ, Q.IsFrameOf k r [z', SSn.nu0' k r z z' μsec ζ] Fr := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Rep».«Core».«TC».«MC».«DT».«frame'_exists» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_frame__exists_8f56a1d0d167
