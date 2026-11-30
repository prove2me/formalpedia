-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.lattice_index_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:06.941299+00:00
-- url     : https://prove2.me/submissions/b2ee0237-92ff-4948-9915-0b95747fb1bf

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_a7.hex_bf.Thm_Formalism_MainNotions_KappaEndpoints_chk_I_le_La
import Theorems.hex_29.hex_13.Thm_Formalism_MainNotions_KappaEndpoints_chk_Thp_le_La
import Theorems.hex_22.hex_04.Thm_Formalism_MainNotions_KappaEndpoints_L0_inf_W_eq
import Theorems.hex_e3.hex_8a.Thm_Formalism_MainNotions_KappaEndpoints_Th_eq_Lam_one_inf_W
import Theorems.hex_e2.hex_9a.Thm_Formalism_MainNotions_KappaEndpoints_La_le_intersection
import Theorems.hex_00.hex_91.Thm_Formalism_HermitianLatticeCounting_Final_S6_indexChain
import Theorems.hex_7b.hex_60.Thm_Formalism_HermitianLatticeCounting_Final_S6_relIndexInter
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' : LFlag S r T')
  (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z)
include hΛ hz hz'
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (g : ℕ) (h0 : idx S (t3L Λ F F') (lamOneLattice Λ F F') ≠ 0) :
    0 < idx S (L0sub Λ F ⊓ toO S (Hp Λ F F')) (La Λ g F F') ∧
    0 < idx S (La Λ g F F') (Thp Λ F F' ⊔ toO S (Isp F.fl F'.fl)) ∧
    idx S (L0sub Λ F ⊓ toO S (Hp Λ F F')) (La Λ g F F') * idx S (La Λ g F F') (Thp Λ F F' ⊔ toO S (Isp F.fl F'.fl)) ≤
      idx S (t3L Λ F F') (lamOneLattice Λ F F') ∧
    idx S (t3L Λ F F' ⊓ t3L' Λ F F') (lamOneLattice Λ F F') ≠ 0 ∧
    idx S (La Λ g F F') (Thp Λ F F' ⊔ toO S (Isp F.fl F'.fl)) ≤ idx S (t3L Λ F F' ⊓ t3L' Λ F F') (lamOneLattice Λ F F') := by
  rw [L0_inf_W_eq Λ hΛ F F' hz hz', Th_eq_Lam_one_inf_W Λ hΛ F F' hz hz']
  have hTh : lamOneLattice Λ F F' ⊓ toO S (Hp Λ F F') ≤ La Λ g F F' := by
    rw [← Th_eq_Lam_one_inf_W Λ hΛ F F' hz hz']
    exact sup_le (chk_Thp_le_La Λ hΛ g F F' hz hz') (chk_I_le_La Λ hΛ g F F' hz hz')
  have hLa := La_le_intersection Λ hΛ F F' hz hz' g
  have hLa1 : La Λ g F F' ≤ t3L Λ F F' ⊓ toO S (Hp Λ F F') := fun x hx => ⟨(hLa hx).1.1, (hLa hx).2⟩
  obtain ⟨c1, c2⟩ := Formalism.HermitianLatticeCounting.Final.S6.indexChain S.V (lamOneLattice Λ F F').toAddSubgroup (t3L Λ F F').toAddSubgroup
    (toO S (Hp Λ F F')).toAddSubgroup (La Λ g F F').toAddSubgroup hTh hLa1 h0
  have d1 := Formalism.HermitianLatticeCounting.Final.S6.relIndexInter S.V (lamOneLattice Λ F F').toAddSubgroup (t3L Λ F F').toAddSubgroup
    (toO S (Hp Λ F F')).toAddSubgroup ((t3L Λ F F').toAddSubgroup ⊓ (toO S (Hp Λ F F')).toAddSubgroup) le_rfl
  have d2 := Formalism.HermitianLatticeCounting.Final.S6.relIndexInter S.V (lamOneLattice Λ F F').toAddSubgroup
    ((t3L Λ F F' ⊓ t3L' Λ F F').toAddSubgroup) (toO S (Hp Λ F F')).toAddSubgroup (La Λ g F F').toAddSubgroup hLa
  have d3 := Formalism.HermitianLatticeCounting.Final.S6.relIndexInter S.V (lamOneLattice Λ F F').toAddSubgroup (t3L Λ F F').toAddSubgroup ⊤
    ((t3L Λ F F' ⊓ t3L' Λ F F').toAddSubgroup) (fun x hx => ⟨hx.1, trivial⟩)
  rw [inf_top_eq] at d3
  have n3 : (lamOneLattice Λ F F').toAddSubgroup.relIndex (t3L Λ F F' ⊓ t3L' Λ F F').toAddSubgroup ≠ 0 :=
    fun h => h0 (Nat.eq_zero_of_zero_dvd (h ▸ d3))
  have n1 : ((lamOneLattice Λ F F').toAddSubgroup ⊓ (toO S (Hp Λ F F')).toAddSubgroup).relIndex
      ((t3L Λ F F').toAddSubgroup ⊓ (toO S (Hp Λ F F')).toAddSubgroup) ≠ 0 :=
    fun h => h0 (Nat.eq_zero_of_zero_dvd (h ▸ d1))
  rw [← c1] at n1
  refine ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul n1), Nat.pos_of_ne_zero (right_ne_zero_of_mul n1), ?_, n3,
    Nat.le_of_dvd (Nat.pos_of_ne_zero n3) d2⟩
  exact c1.le.trans c2
end Formalism.MainNotions.KappaEndpoints
