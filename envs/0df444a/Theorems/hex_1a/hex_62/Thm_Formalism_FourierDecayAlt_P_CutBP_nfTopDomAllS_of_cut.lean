-- Prove2me | Theorems.hex_1a.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopDomAllS_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfTopDomAllS_of_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:59:20.186332+00:00
-- url     : https://prove2.me/theorems/1a625650-2054-56f5-9ca0-4dad96761b9a
-- title:
--   Cut BP: nf Top Dom All S of cut
-- statement:
--   The Cut BP construction uses the nf Top Dom All S of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFDomS.lean#L145-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFDomS.lean#L145-L176

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_59.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtwAsm
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.nfTopDomAllS_of_cut (hZ : NFDomZero) (hP : NFDomPtwS) (hL : DominatedL2OperatorBound) (hM : NFDomMeas) : NFTopDomAllS := by sorry
