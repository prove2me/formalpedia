-- Prove2me | solution 2 for GlobalTheory.LatTransfer.avg_of_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:17:52.771643+00:00
-- url     : https://prove2.me/submissions/3d6e9e70-25ad-4d7f-a3df-bd1ac3073df0

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralIndicatorEqLatticeCount
import Theorems.hex_37.hex_c9.Thm_P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LatTransfer
open GlobalTheory.UnitLemma
theorem _root_.solution {H : Type} [Group H] (u : H → ℂ) (c : ℂ) (hu : ∀ h, u h = c) : avg u = c := by
  first
  | exact (P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65 u c (fun h => (hu h)))
  | (intros; exact (P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65 u c (fun h => (hu h))))
  | (apply P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65 <;> first | assumption | infer_instance)
