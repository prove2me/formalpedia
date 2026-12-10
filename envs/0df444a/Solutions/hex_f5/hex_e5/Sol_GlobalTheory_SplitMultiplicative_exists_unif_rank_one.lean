-- Prove2me | solution 1 for GlobalTheory.SplitMultiplicative.exists_unif_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:22.909273+00:00
-- url     : https://prove2.me/submissions/39153e96-7f25-44a2-885b-038cb2a0063b

import Mathlib
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationUnconditiona
import Definitions.hex_1f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianAndSpecialFibre
import Theorems.hex_21.hex_54.Thm_GlobalTheory_SplitMultiplicative_exists_setting
import Theorems.hex_be.hex_47.Thm_GlobalTheory_TateUnif_isProper_of_subsingleton
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_TateUnif_rank_add_dim
import Theorems.hex_95.hex_9c.Thm_GlobalTheory_UU_exists_degData_unif_unconditional
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SplitMultiplicative
open IsLocalRing
open GlobalTheory.UU GlobalTheory.MultiplicativeTorusSetting GlobalTheory.TateUnif
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
namespace GlobalTheory.SplitMultiplicative
theorem _root_.solution (hV : CDVR V) : ∃ (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) (_ : GrpObj G) (_ : IsCommMonObj G) (D : DegData V (IsLocalRing.maximalIdeal V)) (_ : Unif (IsLocalRing.maximalIdeal V) D A G), IsSemiAbelian G ∧ A.g = 1 ∧ Module.finrank ℤ D.toPre.X = 1 ∧ D.toPre.P.g = 0 := by
  obtain ⟨A, G, _, _, s, hA, -, hnp⟩ := exists_setting hV
  obtain ⟨D, U, -⟩ := GlobalTheory.UU.exists_degData_unif_unconditional V A G s
  have hR : AdmBase V (IsLocalRing.maximalIdeal V) :=
    have := hV.1
    ⟨inferInstance, inferInstance, inferInstance, hV.2.1⟩
  have h := rank_add_dim hR s.semi U
  have h0 : Module.finrank ℤ D.toPre.X ≠ 0 := fun h0 => by
    have : Subsingleton D.toPre.X := Module.finrank_zero_iff.1 h0
    exact hnp (isProper_of_subsingleton (U.gt 0))
  exact ⟨A, G, inferInstance, inferInstance, D, U, s.semi, hA, by omega, by omega⟩
end GlobalTheory.SplitMultiplicative
