-- Prove2me | solution 1 for GlobalTheory.AdelicLattice.inclLat_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:37.329782+00:00
-- url     : https://prove2.me/submissions/2eddf07c-ee38-4ab3-86ee-08cab4934de4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice
namespace GlobalTheory.AdelicLattice
theorem _root_.solution (I : AutInst) (a : 𝓞 I.E) (x : I.L) :
    inclLat I (a • x) = Inhab.psi I.F I.E a • inclLat I x :=
  Subtype.ext (funext fun i => map_mul (Formalism.UG.inclE (F := I.F) (Af I.F)) (a : I.E) (x.1 i))
end GlobalTheory.AdelicLattice
