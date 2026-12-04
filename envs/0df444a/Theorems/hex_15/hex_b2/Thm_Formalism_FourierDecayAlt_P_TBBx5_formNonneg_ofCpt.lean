-- Prove2me | Theorems.hex_15.hex_b2.Thm_Formalism_FourierDecayAlt_P_TBBx5_formNonneg_ofCpt
-- name    : Formalism.FourierDecayAlt.P.TBBx5.formNonneg_ofCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:11.350494+00:00
-- url     : https://prove2.me/theorems/15b20dae-380a-5267-86cb-a9d69aa40b5e
-- title:
--   TBBx5: form Nonneg of Cpt
-- statement:
--   The TBBx5 construction uses the form Nonneg of Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptManual.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptManual.lean#L22-L23

import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptDefs
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.TBBx5.formNonneg_ofCpt (hA : P5.ThmPActualCpt) (hFP : PBL.FormPosCpt) (p : KB.Pl P Wp Wq) : FormNonnegCpt p := by sorry
