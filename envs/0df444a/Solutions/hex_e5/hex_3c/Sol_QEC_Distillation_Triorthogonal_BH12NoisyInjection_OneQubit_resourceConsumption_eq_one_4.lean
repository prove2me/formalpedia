-- Prove2me | solution 4 for QEC.Distillation.Triorthogonal.BH12NoisyInjection.OneQubit.resourceConsumption_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:09.498872+00:00
-- url     : https://prove2.me/submissions/62a036d6-1027-4531-bd04-42ef8fdc1990

import Mathlib
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
import Definitions.hex_dd.hex_cf.Def_QEC_Coding_Stabilizer_Measurement
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12NoisyInjection
open Semantics
open Coding
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
open QEC.Distillation.Triorthogonal.BH12NoisyInjection.OneQubit
open Semantics.Qubit
open OneQubitMagic
theorem solution : resourceConsumption = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold resourceConsumption; first | rfl | simp_all | ring | omega | grind | aesop)
