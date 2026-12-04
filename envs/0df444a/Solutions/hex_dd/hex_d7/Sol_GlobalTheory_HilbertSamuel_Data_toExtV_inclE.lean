-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.toExtV_inclE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:39:52.682765+00:00
-- url     : https://prove2.me/submissions/544a50f8-3f7f-483a-826c-c8fdcf728635

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_b7.hex_0d.Thm_GlobalTheory_HilbertSamuel_Geo_toExt_mulE
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} (E : Type) [Field E] [NumberField E] [Algebra F E]
variable (X)
namespace GlobalTheory.HilbertSamuel.Data
theorem _root_.solution {j : ℕ} (hj : j ≤ X.T) (f : H0 X.str (X.adj₂ j) ⊤) :
    X.toExtV E j (X.inclE hj f) = (X.baseChange E).inclE hj (X.toExt₂ E j f) :=
  Subtype.ext (X.toExt_mulE E j f)
end GlobalTheory.HilbertSamuel.Data
