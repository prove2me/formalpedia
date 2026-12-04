-- Prove2me | solution 1 for GlobalTheory.Vert.chiLen_eq_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:36:10.77248+00:00
-- url     : https://prove2.me/submissions/a3db9ce7-8a27-4793-924a-0ec686f8281c

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_hdim_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {S : ShortComplex X.Modules}
namespace GlobalTheory.Vert
theorem _root_.solution (k : Type) [Field k] [Algebra k Γ(X, ⊤)] (F : X.Modules) :
    chiLen k F = chi k F :=
  finsum_congr fun n => by
    rw [hdim_def, Module.length_eq_rank, Cardinal.toNat_toENat]; rfl
end GlobalTheory.Vert
