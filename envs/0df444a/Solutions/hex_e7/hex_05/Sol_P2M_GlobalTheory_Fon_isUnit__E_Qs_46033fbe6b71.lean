-- Prove2me | solution 1 for P2M_GlobalTheory_Fon_isUnit__E_Qs_46033fbe6b71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:59:56.577397+00:00
-- url     : https://prove2.me/submissions/dab1df4f-b4c5-4b86-ae71-7c085cde2ca7

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Theorems.hex_e7.hex_b6.Thm_GlobalTheory_Fon_cyclotomicFrobenius_iteratedVariable_eq_mul
import Theorems.hex_24.hex_f5.Thm_P2M_GlobalTheory_Fon_isUnit__E_Xs_bfc44c237487

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ)
variable {l}
variable (l) (R : Type) [CommRing R]
variable {l R}
variable [Fact l.Prime]
variable (l R)
namespace GlobalTheory.Fon
theorem _root_.solution (s : ℕ) : IsUnit (ιE l R (Qs l R s)) := by
  have h := (isUnit_ιE_Xs l R s).map (completedLocalizedLinearFrobenius l R)
  rw [completedLocalizedLinearFrobenius_comp, cyclotomicFrobenius_iteratedVariable_eq_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_right h
end GlobalTheory.Fon
