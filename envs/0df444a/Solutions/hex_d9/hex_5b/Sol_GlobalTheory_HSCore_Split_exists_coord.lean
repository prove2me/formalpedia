-- Prove2me | solution 1 for GlobalTheory.HSCore.Split.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:10:21.598529+00:00
-- url     : https://prove2.me/submissions/28dd0838-9dff-4bee-a8ef-e88c0dd9a945

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecHeightSmulAlgebraMap
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_HSCore_exists_coord_atPoints
import Theorems.hex_45.hex_b3.Thm_GlobalTheory_HSCore_RatPt_ptHeight_geomPt
import Theorems.hex_52.hex_c1.Thm_GlobalTheory_HSCore_Split_along_surjective
import Theorems.hex_08.hex_84.Thm_GlobalTheory_HSCore_Split_geomPts_eq
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_HSCore_RatPt_geomPt_injective
import Theorems.hex_4d.hex_9c.Thm_GlobalTheory_Adelic_Tuple_IsGoodSection_finite_geomPts
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_dc.hex_03.Thm_GlobalTheory_HilbertSamuel_Geo_isGood_baseChange_iff
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
variable {G : Geo K} {s : Fin G.D → Fin G.N → K}
variable {F : Type} [Field F] [NumberField F] (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
  (s : Fin G.D → Fin G.N → E)
variable {G E s}
namespace GlobalTheory.HSCore
namespace Split
theorem _root_.solution (h : Split G.toTuple E s) (hs : (G.baseChange E).IsGood s) :
    ∃ (x : Fin (G.geomPts E (G.linSection E s)).ncard ≃ RatPt (G.baseChange E) s)
      (Co : Coord (G.baseChange E) hs (G.geomPts E (G.linSection E s)).ncard),
      Co.AtPoints x ∧ G.cycleHeight E (G.linSection E s) = ∑ p, (x p).ht := by
  have hfin := (Geo.isGood_baseChange_iff.1 hs).finite_geomPts
  have : Finite (RatPt (G.baseChange E) s) :=
    (Set.finite_range_iff (RatPt.geomPt_injective hs)).1 (h.geomPts_eq ▸ hfin)
  have e : Nat.card (RatPt (G.baseChange E) s) = (G.geomPts E (G.linSection E s)).ncard := by
    rw [h.geomPts_eq, Set.ncard_range_of_injective (RatPt.geomPt_injective hs)]
  let x := (Finite.equivFinOfCardEq e).symm
  obtain ⟨Co, hCo⟩ := exists_coord_atPoints hs h.along_surjective x
  refine ⟨x, Co, hCo, ?_⟩
  rw [HermSys.cycleHeight]
  refine (finsum_mem_congr h.geomPts_eq fun _ _ => rfl).trans ?_
  rw [finsum_mem_range (RatPt.geomPt_injective hs), ← finsum_comp_equiv x, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun p _ => (x p).ptHeight_geomPt
end Split
end GlobalTheory.HSCore
