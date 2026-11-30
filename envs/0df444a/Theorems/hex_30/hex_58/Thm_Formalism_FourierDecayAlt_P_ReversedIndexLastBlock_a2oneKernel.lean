-- Prove2me | Theorems.hex_30.hex_58.Thm_Formalism_FourierDecayAlt_P_ReversedIndexLastBlock_a2oneKernel
-- name    : Formalism.FourierDecayAlt.P.ReversedIndexLastBlock.a2oneKernel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:40:57.08644+00:00
-- url     : https://prove2.me/theorems/3058b11d-f61f-459d-ac8f-064d08a3f9f3
-- title:
--   Reversed Index Last Block: a2one Kernel
-- statement:
--   The Reversed Index Last Block construction uses the a2one Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondKernelPropertyKernel.lean#L163-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondKernelPropertyKernel.lean#L163-L171

import Definitions.hex_07.hex_3d.Def_Formalism_HermitianCurvature_StatementA
import Definitions.hex_e8.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondKernelPropertyKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ReversedIndexLastBlock
open Formalism.DoubleCosetMeasures

theorem Formalism.FourierDecayAlt.P.ReversedIndexLastBlock.a2oneKernel : Formalism.FourierDecayAlt.A.LevelOneKernelPair := by sorry
