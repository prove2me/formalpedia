-- Prove2me | Theorems.hex_36.hex_b0.Thm_GlobalTheory_T_self_dual_lattice_of_level_class
-- name    : GlobalTheory.T.self_dual_lattice_of_level_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T21:16:05.390653+00:00
-- url     : https://prove2.me/theorems/36b0e8d0-dd71-5ae5-9f63-5c19bf44bc1a
-- title:
--   T: self dual lattice of level class
-- statement:
--   The T construction uses the self dual lattice of level class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeOfLevelClassStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeOfLevelClassStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOfLevelClass
import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_96.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOfLevelClassStatement
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.self_dual_lattice_of_level_class : ∀ (D : D7) (Tu : Type) (Cl : LevCh D Tu) (t0 : Tu), Cl.Is t0 → ∀ (i : Fin D.R.m), letI : IsCMField D.host.E := D.host.isCMField_hostE; GlobalTheory.UCls.SelfDualLat (GlobalTheory.MassLink.gm D i) (GlobalTheory.MassLink.lat Cl i) := by sorry
