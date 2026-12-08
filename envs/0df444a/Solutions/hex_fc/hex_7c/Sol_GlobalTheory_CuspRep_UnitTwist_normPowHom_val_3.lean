-- Prove2me | solution 3 for GlobalTheory.CuspRep.UnitTwist.normPowHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:36:32.119774+00:00
-- url     : https://prove2.me/submissions/0973c220-aba3-4494-b357-801299624769

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.UnitTwist
theorem solution (t : ℝ) (z : ℂˣ) : ((normPowHom t z : ℂˣ) : ℂ) = ((‖(z : ℂ)‖ ^ t : ℝ) : ℂ) := by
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
