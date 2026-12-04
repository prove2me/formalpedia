-- Prove2me | solution 1 for GlobalTheory.GoodFiniteDim.goodFinite_of_hcFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:26.998078+00:00
-- url     : https://prove2.me/submissions/1c002686-4b1e-4578-a2f4-627e59a0b1e6

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
import Theorems.hex_b8.hex_96.Thm_GlobalTheory_GoodFiniteDim_exists_open_subgroup
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev
  Formalism.IndefR
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodFiniteDim
variable {D : D7}
namespace GlobalTheory.GoodFiniteDim
theorem _root_.solution : ∀ D : Formalism.BasicNotions.D7,
    (∀ θ (V : Formalism.BasicNotions.TH.HSp D) S (M : Formalism.IndefR.Mult.DSModel V S) J χ, Formalism.IndefR.Mult.HCFinite θ M J χ) →
      GlobalTheory.HeckeOrthSum.GoodFinite D := by
  intro D h θ hθ pb Pg _ pl _ red ψ _ om _ Sb _ j _ _ hj M β _
  have := h θ _ _ M _ _ hθ (exists_open_subgroup (D.sp.W j) β (GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading.levelDatumAtBasePrime (D.sp.W j) Pg ψ))
  exact Submodule.finiteDimensional_of_le (goodPart_le θ M _ _ _)
end GlobalTheory.GoodFiniteDim
