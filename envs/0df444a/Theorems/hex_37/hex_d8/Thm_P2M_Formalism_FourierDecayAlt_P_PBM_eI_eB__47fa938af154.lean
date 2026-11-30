-- Prove2me | Theorems.hex_37.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_eI_eB__47fa938af154
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_eI_eB__47fa938af154
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:09.047361+00:00
-- url     : https://prove2.me/theorems/37d8d352-e680-562d-ad4c-b38df452fa2e
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM e I e B  47fa938af154: P2 M Formalism Fourier Decay Alt P PBM e I e B  47fa938af154
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM e I e B  47fa938af154 construction uses the P2 M Formalism Fourier Decay Alt P PBM e I e B  47fa938af154 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlkUUMapMuPRn.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlkUUMapMuPRn.lean#L18-L19

import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBM_eI_eB__47fa938af154 (a : Fin r) : eI k r a = eB k r 0 (Sum.inl (Sum.inl a)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«eI_eB'» := P2M_Formalism_FourierDecayAlt_P_PBM_eI_eB__47fa938af154
