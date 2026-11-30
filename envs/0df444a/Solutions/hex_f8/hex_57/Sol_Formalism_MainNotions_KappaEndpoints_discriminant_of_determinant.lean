-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.discriminant_of_determinant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:16:05.720132+00:00
-- url     : https://prove2.me/submissions/56d741d1-94fc-4b9f-b59b-ae1589712b6f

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
import Theorems.hex_e4.hex_9d.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xa
import Theorems.hex_1c.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_nf_X
import Theorems.hex_06.hex_d6.Thm_Formalism_MainNotions_KappaEndpoints_nf_II
import Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_KappaEndpoints_nf_core
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_KappaEndpoints_Q_inf_X_le_I
import Theorems.hex_af.hex_56.Thm_Formalism_MainNotions_KappaEndpoints_lattice_indices_pos
import Theorems.hex_f1.hex_71.Thm_Formalism_MainNotions_KappaEndpoints_frame_determinant_bound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {u : D.what₂.Word} (t : D.s.Term u u) (h : LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t) (hD : FrameDeterminantBound X t) (hB : BOneComparison X t) :
    DiscriminantBound X t := by
  have hΛ := (X.fixed t).1
  have hu := (X.fixed t).2.1
  obtain ⟨j, hj, c, hN⟩ := nf_core X t h.1 h.2.1
  obtain ⟨-, -, g3, -, g5, g6⟩ := nf_gen _ _ _ _ j hj c hN
  have hfin := hN.1.2.1
  rw [nf_II] at hfin
  have hjo : LatticeIndexAndWeightTheory.jOf X t = j := by
    unfold LatticeIndexAndWeightTheory.jOf LatticeIndexAndWeightTheory.Iof
    rw [hfin]; omega
  obtain ⟨hc, -, -, -, hIj, hIj', hXe, hXe', -⟩ := hN.1
  rw [nf_II, nf_Xa] at hIj hIj'
  rw [nf_X, nf_Xa, nf_II] at hXe hXe'
  have hd : Xflag (X.fl t) j ⊓ Isp (X.fl t).fl (X.fl' t).fl = ⊥ := by rw [inf_comm]; exact hIj
  have hd' : Xflag (X.fl' t) j ⊓ Isp (X.fl t).fl (X.fl' t).fl = ⊥ := by rw [inf_comm]; exact hIj'
  have hQX := Q_inf_X_le_I (X.fl t) (X.fl' t) c g3.1 g5.1
  have hzc' : (X.fl t).fl.z - c⁻¹ • (X.fl' t).fl.z ∈ Xsp (X.fl' t) ⊔ Xsp (X.fl t) := by
    have e : (X.fl t).fl.z - c⁻¹ • (X.fl' t).fl.z = (-c⁻¹) • ((X.fl' t).fl.z - c • (X.fl t).fl.z) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul]; abel
    rw [e, sup_comm]
    exact Submodule.smul_mem _ _ g3.1
  have hk' : perpS (hS D) (Xplus (X.fl' t) ⊔ Xplus (X.fl t)) ⊓ Xsp (X.fl' t) = Isp (X.fl' t).fl (X.fl t).fl := by
    rw [sup_comm, g6.1]; exact inf_comm _ _
  have hQX'0 := Q_inf_X_le_I (X.fl' t) (X.fl t) c⁻¹ hzc' hk'
  have hQX' : t3Q (X.fl t) (X.fl' t) ⊓ Xsp (X.fl' t) ≤ Isp (X.fl t).fl (X.fl' t).fl := by
    intro x hx
    have hx' : x ∈ t3Q (X.fl' t) (X.fl t) ⊓ Xsp (X.fl' t) := by
      refine ⟨?_, hx.2⟩
      have h1 := hx.1
      unfold t3Q at h1 ⊢
      rw [sup_comm]; exact h1
    have h2 := hQX'0 hx'
    exact ⟨h2.2, h2.1⟩
  have key := frame_determinant_bound (X.abelian₂ t) hΛ hu (X.fl t) (X.fl' t) j hXe.le hXe'.le hd hd' hQX hQX'
  have hb := (lattice_indices_pos X t h).1
  unfold FrameDeterminantBound at hD
  unfold BOneComparison b1T' at hB
  unfold DiscriminantBound
  rw [hjo] at hD hB
  have hb1 : LatticeIndexAndWeightTheory.b1T X t = idx (hS D) (XLam (X.abelian₂ t) (X.fl t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (Isp (X.fl t).fl (X.fl' t).fl))) := by
    unfold LatticeIndexAndWeightTheory.b1T; rw [hjo]; rfl
  rw [hb1] at hb hB ⊢
  have hbR : (0 : ℝ) < (idx (hS D) (XLam (X.abelian₂ t) (X.fl t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (Isp (X.fl t).fl (X.fl' t).fl))) : ℝ) := by
    exact_mod_cast hb
  rw [le_div_iff₀ (by positivity)]
  have hBR : (idx (hS D) (XLam (X.abelian₂ t) (X.fl t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (Isp (X.fl t).fl (X.fl' t).fl))) : ℝ) ≤
      (idx (hS D) (XLam (X.abelian₂ t) (X.fl' t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl' t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (LatticeIndexAndWeightTheory.Iof X t))) : ℝ) := by exact_mod_cast hB
  push_cast at key
  have hP : (0 : ℝ) ≤ (idx (hS D) (t3L (X.abelian₂ t) (X.fl t) (X.fl' t)) (lamOneLattice (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) *
      (idx (hS D) (t3BN (X.abelian₂ t) (X.fl t) (X.fl' t)) (t3BD (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) := by positivity
  calc _ = ((idx (hS D) (t3L (X.abelian₂ t) (X.fl t) (X.fl' t)) (lamOneLattice (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) *
        (idx (hS D) (t3BN (X.abelian₂ t) (X.fl t) (X.fl' t)) (t3BD (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ)) *
        ((idx (hS D) (XLam (X.abelian₂ t) (X.fl t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (Isp (X.fl t).fl (X.fl' t).fl))) : ℝ) *
        (idx (hS D) (XLam (X.abelian₂ t) (X.fl t))
      ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) j)) ⊔ (X.abelian₂ t ⊓ toO (hS D) (Isp (X.fl t).fl (X.fl' t).fl))) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBR hbR.le) hP
    _ ≤ _ := key
    _ ≤ _ := hD
end Formalism.MainNotions.KappaEndpoints
