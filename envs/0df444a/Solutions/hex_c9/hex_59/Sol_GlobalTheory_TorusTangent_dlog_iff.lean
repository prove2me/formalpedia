-- Prove2me | solution 1 for GlobalTheory.TorusTangent.dlog_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:18.5382+00:00
-- url     : https://prove2.me/submissions/3f4b2cf7-f5a1-4d35-9d48-6738d3d5ec86

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_ed.hex_d5.Thm_GlobalTheory_TorusTangent_fst_inl
import Theorems.hex_97.hex_1c.Thm_GlobalTheory_TorusTangent_gm_mem_constU
import Theorems.hex_e3.hex_2e.Thm_GlobalTheory_TorusTangent_dlog_of_constU
import Theorems.hex_5c.hex_bd.Thm_P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]
namespace GlobalTheory.TorusTangent
theorem _root_.solution (ν : Out.GtPt D (epsR A)) (hb : ν.b = Out.DegPre.zeroT D (epsR A)) (x : D.X) {J}
    (hJ : Good D.P.L (Z := Sp (DualNumber A)) (cpt _) J) {u : DualNumber A}
    (e : (val (ν.s x) (𝟙 (Sp (DualNumber A))) (cpt _) J).val = toStkA (cpt _) u) (a : A) :
    Dlog ν x a ↔ u.snd = u.fst * a := by
  have key : ∀ j, ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφT D (epsR A) ν.b x) j →
      (TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) =
        TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) * a ↔ u.snd = u.fst * a) := by
    intro j hj
    have m := hJ.mem (Out.DegPre.gtφT D (epsR A) ν.b x) (𝟙 (Sp (DualNumber A)))
    have t := gen_trans (ν.isGen x) (𝟙 (Sp (DualNumber A))) (cpt _) (hj trivial) m
    refine dlog_of_constU (w := trF (Out.DegPre.gtφT D (epsR A) ν.b x) Out.DegPre.gtε (𝟙 (Sp (DualNumber A))) (cpt _) j _)
      (Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ ?_ _)
      ((toStkA_valR (𝟙 (Sp (DualNumber A))) (LB.wchart D.P.L (Out.DegPre.gtφT D (epsR A) ν.b x) j) _ hj _).trans ((congrArg Units.val t).trans
        ((Units.val_mul _ _).trans (congrArg _ e)))) a
    obtain ⟨x₀, h₀⟩ := gtφT_const (D := D) (T := epsR A) x k
    exact gm_mem_constU _ _ fst_inl (x := x₀) ((Category.id_comp _).trans (by rw [hb]; exact h₀))
      (D.P.L.U (j k) ⊓ D.P.L.U (J (𝟙 (Sp (DualNumber A)) ≫ Out.DegPre.gtφT D (epsR A) ν.b x k)))
      ⟨Set.mem_iInter.1 (hj trivial) k, Set.mem_iInter.1 m k⟩ _
  refine ⟨fun h => ?_, fun h j hj => (key j hj).2 h⟩
  have m : ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφT D (epsR A) ν.b x) _ :=
    (top_le_iff_cpt (𝟙 (Sp (DualNumber A))) _).2 (hJ.mem (Out.DegPre.gtφT D (epsR A) ν.b x) (𝟙 (Sp (DualNumber A))))
  exact (key _ m).1 (h _ m)
end GlobalTheory.TorusTangent
