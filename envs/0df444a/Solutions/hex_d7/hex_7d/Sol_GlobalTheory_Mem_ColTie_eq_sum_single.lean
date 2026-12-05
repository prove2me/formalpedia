-- Prove2me | solution 1 for GlobalTheory.Mem.ColTie.eq_sum_single
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:09:17.49216+00:00
-- url     : https://prove2.me/submissions/a4734cfa-b224-4584-9037-27d4176dfd2b

import Mathlib
import Definitions.hex_6b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZOfSurjective
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMtTie
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfBases
import Theorems.hex_4b.hex_1b.Thm_Formalism_L2_DIV_eq_sum_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColTie
variable {K M : Type} [Field K] [AddCommGroup M] [Module ℂ M] {σ : K →+* ℂ} {n : ℕ}
theorem solution (x : Fin n → K) : x = ∑ i, x i • (Pi.single i (1 : K) : Fin n → K) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
