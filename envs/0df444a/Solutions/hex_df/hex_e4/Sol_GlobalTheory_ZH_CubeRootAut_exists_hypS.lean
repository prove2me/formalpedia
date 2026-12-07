-- Prove2me | solution 1 for GlobalTheory.ZH.CubeRootAut.exists_hypS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:42.422488+00:00
-- url     : https://prove2.me/submissions/278c7f06-5a41-4018-b504-ae803eebde14

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_ZH_CubeRootAut_hypS_eisensteinCurve
import Theorems.hex_2a.hex_29.Thm_GlobalTheory_CMCurve_isElliptic_eisensteinCurve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CubeRootAut
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.WeierstrassCurve GlobalTheory.CMCurve GlobalTheory.AddLaw
namespace GlobalTheory.ZH.CubeRootAut
theorem _root_.solution : Laws → ∀ (K : Type) [Field K] [CharZero K] (ω : K), ω ^ 2 + ω + 1 = 0 →
    ∃ P : PolAV (Sp K), P.g = 1 ∧ HypS P.A P.L := by
  intro hL K _ _ ω hω
  have := isElliptic_eisensteinCurve (R := K) (Ne.isUnit three_ne_zero)
  exact ⟨ellPolAV (eisensteinCurve K), rfl, hypS_eisensteinCurve hL.cube hω⟩
end GlobalTheory.ZH.CubeRootAut
