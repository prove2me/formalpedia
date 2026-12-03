-- Prove2me | solution 1 for UpperTheory.projectiveBundleFormula_rank_one_of_homotopyInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:30:03.143561+00:00
-- url     : https://prove2.me/submissions/99645fca-34bf-409e-8901-bacf38f78b20

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_c9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijectiveStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_17.hex_85.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveBundleFormulaRankOneOfHomotopyInvarian
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
import Theorems.hex_0f.hex_f6.Thm_GlobalTheory_EtC_cpow_zero
import Theorems.hex_6b.hex_92.Thm_GlobalTheory_T_quasiIso_hypercohomology_bijective
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_T_tateTwistCupProduct_graded_comm
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_T_tateTwistCup_unit_and_primitiveRoot_classes
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf Simplicial
noncomputable section
namespace UpperTheory.Rank1
private theorem chains_qi (R : Type) [CommRing R] (E : Spc) : QuasiIso ((chains R).map (fst1 E)) := by
  have hH : Homotopy ((chainsN R).map (𝟙 (X1 E))) ((chainsN R).map (fst1 E ≫ sec1 E)) :=
    ((H1 E).whiskerRight (free R)).toChainHomotopy
  have hH' : Homotopy ((chains R).map (𝟙 (X1 E))) ((chains R).map (fst1 E ≫ sec1 E)) :=
    hH.extend ComplexShape.embeddingDownNat
  let e : HomotopyEquiv ((chains R).obj (X1 E)) ((chains R).obj E) :=
    { hom := (chains R).map (fst1 E)
      inv := (chains R).map (sec1 E)
      homotopyHomInvId := (Homotopy.ofEq ((chains R).map_comp _ _).symm).trans
        (hH'.symm.trans (Homotopy.ofEq ((chains R).map_id _)))
      homotopyInvHomId := Homotopy.ofEq (by
        rw [← CategoryTheory.Functor.map_comp, diagonal_section_fst, CategoryTheory.Functor.map_id]) }
  exact e.quasiIso_hom
private theorem eqv1 (R : Type) [CommRing R] (E : Spc) (F : Shv R) : Eqv R (fst1 E) F := by
  haveI := chains_qi R E
  exact fun n => GlobalTheory.T.quasiIso_hypercohomology_bijective R ((chains R).map (fst1 E)) F n
section
variable {q : ℕ} {X : Spc}
private theorem cast_cast {n i n' i' n'' i'' : ℤ} (h1 : n = n') (h2 : i = i') (h3 : n' = n'') (h4 : i' = i'') (x : Ht q X n i) :
    (x.cast h1 h2).cast h3 h4 = x.cast (h1.trans h3) (h2.trans h4) := by
  subst h1 h2 h3 h4
  rfl
private theorem cast_bij {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') :
    Function.Bijective (Ht.cast h1 h2 : Ht q X n i → Ht q X n' i') := by
  subst h1 h2
  exact Function.bijective_id
private theorem cup_one' [NeZero q] (hX : Inv q X) {n i : ℤ} (x : Ht q X n i) :
    cup q x (one q X) = x.cast (by ring) (by ring) := by
  rw [GlobalTheory.T.tateTwistCupProduct_graded_comm q X x (one q X), (GlobalTheory.T.tateTwistCup_unit_and_primitiveRoot_classes q).1 X hX x, mul_zero, Int.negOnePow_zero, one_smul,
    cast_cast]
private theorem cup_one_cast [NeZero q] (hX : Inv q X) {n i m j : ℤ} (x : Ht q X n i) (hm : 0 = m) (hj : 0 = j) :
    cup q x ((one q X).cast hm hj) = x.cast (by omega) (by omega) := by
  subst hm hj
  exact cup_one' hX x
end
end UpperTheory.Rank1
end
private theorem bijective_cast_cup_cpow_of_eq_zero {q : ℕ} [NeZero q] {X : Spc} (hX : Inv q X) (x : Ht q X 2 1) (k : ℕ) (hk : k = 0)
    {N I a b : ℤ} (ha : N + 2 * (k : ℤ) = a) (hb : I + (k : ℤ) = b) :
    Function.Bijective (fun y : Ht q X N I => Ht.cast ha hb (cup q y (cpow q x k))) := by
  subst hk
  have e : ∀ y : Ht q X N I, Ht.cast ha hb (cup q y (cpow q x 0)) = y.cast (by omega) (by omega) := by
    intro y
    rw [cpow_zero, UpperTheory.Rank1.cup_one_cast hX, UpperTheory.Rank1.cast_cast]
  simp only [e]
  exact UpperTheory.Rank1.cast_bij _ _
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf Simplicial
namespace UpperTheory
theorem _root_.solution :
    ∀ (q : ℕ) [NeZero q] (E : Spc), Inv q E → PBF q E 1 := by
  intro q _ E hE
  have hX : Inv q (pullback (triv E 1) (PGL.pr 1)) := fun U hU =>
    hE U (hU.map (((pullback.fst (triv E 1) (PGL.pr 1)).app _).app _))
  intro n i
  simp only [Fin.sum_univ_one]
  have hp := UpperTheory.Rank1.eqv1 (ZMod q) E (tw q (i - ((0 : Fin 1) : ℕ))) (n - 2 * ((0 : Fin 1) : ℕ))
  exact ((bijective_cast_cup_cpow_of_eq_zero hX _ _ rfl _ _).comp hp).comp (Equiv.piUnique _).bijective
end UpperTheory
