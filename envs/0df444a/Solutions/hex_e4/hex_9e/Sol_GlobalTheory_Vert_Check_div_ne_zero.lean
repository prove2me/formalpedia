-- Prove2me | solution 1 for GlobalTheory.Vert.Check.div_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:51.963055+00:00
-- url     : https://prove2.me/submissions/82a3bfd0-d834-4727-b734-dfa2f427300e

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Theorems.hex_da.hex_26.Thm_GlobalTheory_Vert_Check_not_isEff_neg_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
namespace GlobalTheory.Vert.Check
theorem _root_.solution {g : O} (hg : g ≠ 0) (hm : g ∈ maximalIdeal O) : Z.div g hg ≠ 0 := fun h =>
  not_isEff_neg_div (Z := Z) hg hm ⟨1, by rw [h, ofEff_one, neg_zero]⟩
end GlobalTheory.Vert.Check
