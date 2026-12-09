-- Prove2me | Theorems.hex_12.hex_c2.Thm_P2M_GlobalTheory_HCF_Equi_continuous_pInf__bec02d016be6
-- name    : P2M_GlobalTheory_HCF_Equi_continuous_pInf__bec02d016be6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:22:53.00586+00:00
-- url     : https://prove2.me/theorems/12c2a06e-b5a4-58e5-9096-e7084228bea5
-- title:
--   P2 M Global Theory HCF Equi continuous p Inf  bec02d016be6: P2 M Global Theory HCF Equi continuous p Inf  bec02d016be6
-- statement:
--   The P2 M Global Theory HCF Equi continuous p Inf  bec02d016be6 construction uses the P2 M Global Theory HCF Equi continuous p Inf  bec02d016be6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFormsEquicontinuousOnBand.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFormsEquicontinuousOnBand.lean#L20-L23

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_e8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGLStatement
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenformsStatement
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_61.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology Pointwise
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Equi
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_HCF_Equi_continuous_pInf__bec02d016be6 : Continuous (pInf E) := by sorry

alias «GlobalTheory».«HCF».«Equi».«continuous_pInf'» := P2M_GlobalTheory_HCF_Equi_continuous_pInf__bec02d016be6
