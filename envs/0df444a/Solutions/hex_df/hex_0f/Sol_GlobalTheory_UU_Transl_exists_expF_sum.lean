-- Prove2me | solution 1 for GlobalTheory.UU.Transl.exists_expF_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:35.799125+00:00
-- url     : https://prove2.me/submissions/ee2fc616-f259-4ba6-b600-ba2094c8b55a

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_UU_ExpLin_sval_comb
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_45.hex_ef.Thm_GlobalTheory_UU_Transl_sval_zeroSec
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {U : PreU I D A G} {T : Over (Spec (CommRingCat.of R))} {F : Type} [Field F] [Algebra (FractionRing R) F]
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.UU.Transl
theorem _root_.solution {k : ℕ}
    (hlin : ∀ t t' t'' s s' s'' (c : F), U.ExpF F k t s → U.ExpF F k t' s' →
      (∀ j, t''.f j = liftFun A.A _ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) * t.f j + t'.f j) →
      (∀ α j, (s'' α).f j = DegPre.constBF D F c _ * (s α).f j + (s' α).f j) → U.ExpF F k t'' s'')
    (n : ℕ) (c : Fin n → F) (t : Fin n → LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F))) (s : Fin n → Raw D F k)
    (h : ∀ i, U.ExpF F k (t i) (s i)) : ∃ t₀ s₀, U.ExpF F k t₀ s₀ ∧
      (∀ z J, Good A.L z J → sval (L := A.L) t₀ (𝟙 _) z J =
        ∑ i, gs (𝟙 _) z ⊤ (scal (fst (TFK (R := R) F) A.A).left (c i)) * sval (L := A.L) (t i) (𝟙 _) z J) ∧
      ∀ α z J, Good D.P.L z J → sval (s₀ α) (𝟙 _) z J =
        ∑ i, gs (𝟙 _) z ⊤ (scal (fst (TF (R := R) F) D.P.A).left (c i)) * sval (s i α) (𝟙 _) z J := by
  induction n with
  | zero =>
    refine ⟨zeroSec _, fun _ => zeroSec _, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun Z rA y rG _ _ z JA JG _ _ => ?_, fun α Z rF rB _ z J _ => ?_⟩, fun z J _ => ?_, fun α z J _ => ?_⟩
    · exact ((congrArg (_ * ·) (sval_zeroSec _ _ _)).trans (mul_zero _)).trans (Fin.sum_univ_zero _).symm
    · exact (sval_zeroSec _ _ _).trans (Fin.sum_univ_zero _).symm
    · exact (sval_zeroSec _ _ _).trans (Fin.sum_univ_zero _).symm
    · exact (sval_zeroSec _ _ _).trans (Fin.sum_univ_zero _).symm
  | succ n ih =>
    obtain ⟨t₁, s₁, e, vt, vs⟩ := ih (fun i => c i.succ) (fun i => t i.succ) (fun i => s i.succ) fun i => h i.succ
    refine ⟨comb (scal (fst (TFK (R := R) F) A.A).left (c 0)) (t 0) t₁,
      fun α => comb (scal (fst (TF (R := R) F) D.P.A).left (c 0)) (s 0 α) (s₁ α),
      hlin _ _ _ _ _ _ (c 0) (h 0) e (fun _ => rfl) (fun _ _ => rfl), fun z J hJ => ?_, fun α z J hJ => ?_⟩
    · rw [Fin.sum_univ_succ, ← vt z J hJ]
      exact ExpLin.sval_comb _ (fun _ => rfl) _ z hJ
    · rw [Fin.sum_univ_succ, ← vs α z J hJ]
      exact ExpLin.sval_comb _ (fun _ => rfl) _ z hJ
end GlobalTheory.UU.Transl
