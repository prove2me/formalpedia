-- Prove2me | solution 1 for GlobalTheory.AbelianPDiv.exists_isPullback_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:59:50.526788+00:00
-- url     : https://prove2.me/submissions/c998903d-2d33-469e-ad90-183137e9229a

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_GrpTangent_pullback_map_mulN
import Theorems.hex_e1.hex_3e.Thm_GlobalTheory_MulEtaleDvr_pullback_map_mulN
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R]
namespace GlobalTheory.AbelianPDiv
theorem _root_.solution (y : SpAlg O R ⟶ A)
    (h : IsPullback y.left (spMap (algebraMap O R)) (mulN A N).left η[A].left)
    (K : Type) [CommRing K] [Algebra O K] :
    ∃ y' : SpAlg K (K ⊗[O] R) ⟶ (Over.pullback (spMap (algebraMap O K))).obj A,
      IsPullback y'.left (spMap (algebraMap K (K ⊗[O] R)))
        (mulN ((Over.pullback (spMap (algebraMap O K))).obj A) N).left
        η[(Over.pullback (spMap (algebraMap O K))).obj A].left := by
  let t := spMap (algebraMap O K)
  let B := (Over.pullback t).obj A
  have P1 : IsPullback (spMap (Algebra.TensorProduct.includeRight (R := O) (A := K) (B := R)).toRingHom)
      (spMap (algebraMap K (K ⊗[O] R))) (spMap (algebraMap O R)) t :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct O K R)).flip
  have P2 := P1.paste_horiz h
  have w : pullback.fst A.hom t ≫ (mulN A N).left = (mulN B N).left ≫ pullback.fst A.hom t := by
    rw [← GrpTangent.pullback_map_mulN]
    exact (pullback.lift_fst _ _ _).symm
  have Q : IsPullback (pullback.fst A.hom t) (mulN B N).left (mulN A N).left (pullback.fst A.hom t) := by
    refine IsPullback.of_bot ?_ w (IsPullback.of_hasPullback A.hom t)
    rw [Over.w (mulN A N)]
    exact (Over.w (mulN B N)).symm ▸ IsPullback.of_hasPullback A.hom t
  rw [← GrpTangent.one_pullback_left_fst] at P2
  let l := Q.lift _ (spMap (algebraMap K (K ⊗[O] R)) ≫ η[B].left) (P2.w.trans (Category.assoc _ _ _).symm)
  have hl : l ≫ (mulN B N).left = spMap (algebraMap K (K ⊗[O] R)) ≫ η[B].left := Q.lift_snd _ _ _
  have h4 : η[B].left ≫ B.hom = 𝟙 _ := Over.w η[B]
  refine ⟨Over.homMk l ?_, IsPullback.of_right ?_ hl Q⟩
  · rw [← Over.w (mulN B N), ← Category.assoc]
    refine (congrArg (· ≫ B.hom) hl).trans ?_
    rw [Category.assoc, h4]
    exact Category.comp_id _
  · exact (Q.lift_fst _ _ (P2.w.trans (Category.assoc _ _ _).symm)).symm ▸ P2
end GlobalTheory.AbelianPDiv
