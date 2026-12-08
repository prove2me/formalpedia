-- Prove2me | solution 3 for GlobalTheory.UnitVectorPerpCompare.selfDual_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:07:18.776815+00:00
-- url     : https://prove2.me/submissions/9824f871-6c8e-4102-88bc-f332f94333a7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitVectorPerpCompare
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (W : HSpace E) (L : Submodule (𝓞 E) W.V) :
    UnitVectorOrthogonal.IsSelfDualLat W L ↔ SelfDualLatticeComplements.IsSelfDualLattice W L := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold UnitVectorOrthogonal.IsSelfDualLat; try unfold SelfDualLatticeComplements.IsSelfDualLattice; first | tauto | simp_all | grind | aesop)
