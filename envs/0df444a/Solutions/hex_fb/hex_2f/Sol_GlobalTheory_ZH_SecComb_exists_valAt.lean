-- Prove2me | solution 1 for GlobalTheory.ZH.SecComb.exists_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:24.046375+00:00
-- url     : https://prove2.me/submissions/32d2e809-a786-4c78-8966-36ff004dca0a

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitValue
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Theorems.hex_dc.hex_e1.Thm_GlobalTheory_EvVal_powFrame_isGen
import Theorems.hex_06.hex_83.Thm_GlobalTheory_ThetaPtExist_exists_isValueAt
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_6d.hex_cb.Thm_GlobalTheory_UT_EvalLevel_powFrame_isGen
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_ZH_SecValue_kon_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecComb
open GlobalTheory.ZH.SecValue
variable {R : Type} [CommRing R] [IsDomain R] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.ZH.SecComb
theorem _root_.solution (t : SecA A F k) {x} {e : FrAt x} (he : e.IsGen) : ∃ c, ValAt t x e c := by
  obtain ⟨w, hw⟩ := ThetaPtExist.exists_isValueAt A.isLB t x (powFrame A.A A.L x e k) (EvVal.powFrame_isGen A.A A.L x e he k)
  obtain ⟨c, rfl⟩ := kon_surj w
  refine ⟨c, fun z J hJ => ?_⟩
  have := ThetaPtMove.sv_of_isValueAt hw (𝟙 _) z hJ
  rw [Category.id_comp] at this
  exact this
end GlobalTheory.ZH.SecComb
