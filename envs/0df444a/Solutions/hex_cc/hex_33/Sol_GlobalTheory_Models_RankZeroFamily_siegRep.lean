-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.siegRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:46.012721+00:00
-- url     : https://prove2.me/submissions/0cb20db8-a980-4f36-925a-44fd5679a64c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_74.Thm_GlobalTheory_card_torsion_abelianVariety
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZeroFamily
open RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}
namespace GlobalTheory.Models.RankZeroFamily
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h₁ : 1 < N) (hN : N.Coprime p) :
    SiegRep (zeroFamily GlobalTheory.card_torsion_abelianVariety hp h₁ hN) :=
  ⟨isQProjOver_of_isIso _ (inferInstanceAs (IsIso (𝟙 _))), fun _ s o _ _ _ _ =>
    ⟨s, ⟨Category.comp_id _, siegPB_zero (isIso_sieg GlobalTheory.card_torsion_abelianVariety hp h₁ hN o) (isIso_unit _) _⟩,
      fun f hf => (Category.comp_id f).symm.trans hf.1⟩⟩
end GlobalTheory.Models.RankZeroFamily
