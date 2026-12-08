-- Prove2me | Theorems.hex_0b.hex_ee.Thm_GlobalTheory_CompactOpenIntegers_latV_eq
-- name    : GlobalTheory.CompactOpenIntegers.latV_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:25:24.373481+00:00
-- url     : https://prove2.me/theorems/0beee37b-bb70-509a-8229-62443e49199a
-- title:
--   Compact Open Integers: lat V eq
-- statement:
--   The Compact Open Integers construction uses the lat V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L662-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L662-L672

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_36.hex_18.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_latV_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.FinPl
variable {F : Type} [Field F] [NumberField F]
variable {D : D7}

theorem GlobalTheory.CompactOpenIntegers.latV_eq (V : HSp D) (N : Lat V) (P : Pl D → Prop) :
    GlobalTheory.FinPl.latV V N P = AddSubgroup.closure {y | ∃ a ∈ intOn P, ∃ x ∈ N, y = fun i => a ⊗ₜ[D.host.F] x i} := by sorry
