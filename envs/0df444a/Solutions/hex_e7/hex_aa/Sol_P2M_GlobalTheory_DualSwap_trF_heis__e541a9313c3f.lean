-- Prove2me | solution 1 for P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:01.493637+00:00
-- url     : https://prove2.me/submissions/b0c9b37f-af19-457d-a9ce-216d22fe4c12

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_03.hex_2d.Thm_GlobalTheory_DualSwap_symplOH_tr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem solution (w : WO S T) (f : WO S T → ℂ) :
    trF (heisO ψ S T w f) = heisO ψ (dualSp T ΛT hT) (dualSp S ΛS hS) wᵀ (trF f) := by
  funext x
  change ψ (symplOH S T xᵀ w) * f (xᵀ + w) = ψ (symplOH (dualSp T ΛT hT) (dualSp S ΛS hS) xᵀᵀ wᵀ) * f (xᵀ + w)
  rw [symplOH_tr]
