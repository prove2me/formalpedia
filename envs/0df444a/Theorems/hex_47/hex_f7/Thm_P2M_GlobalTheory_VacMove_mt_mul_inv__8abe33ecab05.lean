-- Prove2me | Theorems.hex_47.hex_f7.Thm_P2M_GlobalTheory_VacMove_mt_mul_inv__8abe33ecab05
-- name    : P2M_GlobalTheory_VacMove_mt_mul_inv__8abe33ecab05
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:34:04.62188+00:00
-- url     : https://prove2.me/theorems/47f76e68-60f8-5c00-9e10-afba739ee091
-- title:
--   P2 M Global Theory Vac Move mt mul inv  8abe33ecab05: P2 M Global Theory Vac Move mt mul inv  8abe33ecab05
-- statement:
--   The P2 M Global Theory Vac Move mt mul inv  8abe33ecab05 construction uses the P2 M Global Theory Vac Move mt mul inv  8abe33ecab05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLatticeVacuumOfCarriesLatticeCompletions.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLatticeVacuumOfCarriesLatticeCompletions.lean#L15-L16

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_a6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumOfCarriesLatticeCompletions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacMove
variable {D : D7}

theorem P2M_GlobalTheory_VacMove_mt_mul_inv__8abe33ecab05 (V : HSp D) (g : GA D V) : Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V g⁻¹ = 1 := by sorry

alias «GlobalTheory».«VacMove».«mt_mul_inv'» := P2M_GlobalTheory_VacMove_mt_mul_inv__8abe33ecab05
