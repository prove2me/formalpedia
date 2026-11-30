-- Prove2me | solution 1 for GlobalTheory.VolTransport.conjU_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:55:01.065389+00:00
-- url     : https://prove2.me/submissions/fa74bfea-40cd-48e9-9128-356d07aca77c

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VolTransport
open Formalism.UG
variable {A : Type} [CommRing A] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {σ : A →+* A} {J : Matrix n n A} {J' : Matrix m m A} {T : Matrix m n A}
    {T' : Matrix n m A}
namespace GlobalTheory.VolTransport
theorem _root_.solution [TopologicalSpace A] [IsTopologicalRing A] (h : IsoPair σ J J' T T') :
    Continuous (conjU h) := by
  apply Continuous.subtype_mk
  have hc : Continuous (conjM h) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (Continuous.units_map (conjM h) hc).comp continuous_subtype_val
end GlobalTheory.VolTransport
