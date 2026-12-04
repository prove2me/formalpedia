-- Prove2me | solution 1 for GlobalTheory.ConjSplit.ex_congr_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:37:50.201402+00:00
-- url     : https://prove2.me/submissions/4047f7b9-2633-4b06-8a5d-230fe4ab1886

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugationStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVectorStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsConjSplitPointLatticeLinearMap
import Theorems.hex_c5.hex_5a.Thm_GlobalTheory_ConjSplit_wC_smul_mem
import Theorems.hex_d0.hex_e2.Thm_GlobalTheory_ConjSplit_ex_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  (F : FamilyUnif Xo σ ty) {i : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (F.Di i) ty P)
namespace GlobalTheory.ConjSplit
theorem _root_.solution (ε : ℤˣ) {a : (F.Di i).La} (ha : a ∈ lat hP (((ε : ℤ) : ℂ) * H.rt0)) {z w : ℂ}
    (h : ∃ s, z - w = wC H s) : F.ex i P (z • P a) = F.ex i P (w • P a) := by
  obtain ⟨s, hs⟩ := h
  refine ex_congr F hP ?_
  rw [← sub_smul, hs]
  exact wC_smul_mem hP ε ha s
end GlobalTheory.ConjSplit
