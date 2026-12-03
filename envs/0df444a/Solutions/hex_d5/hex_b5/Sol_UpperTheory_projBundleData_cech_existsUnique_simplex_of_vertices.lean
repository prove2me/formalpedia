-- Prove2me | solution 1 for UpperTheory.projBundleData_cech_existsUnique_simplex_of_vertices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:30:22.276143+00:00
-- url     : https://prove2.me/submissions/fcc38da5-31b8-4572-be8d-a9ff56aa48aa

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_14.hex_74.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataCechExistsUniqueSimplexOfVertices
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_20.hex_28.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_sv_bunF
import Theorems.hex_d3.hex_2c.Thm_UpperTheory_Gal_KunnethLefschetz_G_pts_inj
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
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
private theorem comp_hom_eq_of_coords {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) (U : Scheme.{0})
    (a b : Sx (cech P.e) 0 U)
    (hab : ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) a = ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) b) :
    pts P.e a 0 ≫ P.e = pts P.e b 0 ≫ P.e := by
  have hq : (⟦P.sv (Sx.map P.bunF a) 0⟧ : Quotient (P.relS U)) = ⟦P.sv (Sx.map P.bunF b) 0⟧ := hab
  have hr := Quotient.exact hq
  change P.rel U _ _ at hr
  rw [PBData.sv_bunF, PBData.sv_bunF] at hr
  obtain ⟨h, u, hu⟩ := hr
  exact P.inj _ _ h u hu
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory
theorem _root_.solution :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) (n : ℕ) (U : Scheme.{0}) (t : Fin (n + 1) → Sx (cech P.e) 0 U),
        (∀ i j, ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) (t i) = ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) (t j)) →
        ∃! z : Sx (cech P.e) n U, ∀ i, Sx.along z (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) = t i := by
  intro T W r d P n U t ht
  let y : Fin (n + 1) → (U ⟶ P.T') := fun i => pts P.e (t i) 0
  have hy : ∀ i, y i ≫ P.e = y 0 ≫ P.e := fun i => comp_hom_eq_of_coords P U (t i) (t 0) (ht i 0)
  have key : ∀ (z : Sx (cech P.e) n U) (i : Fin (n + 1)),
      Sx.along z (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) = t i ↔ pts P.e z i = y i := by
    intro z i
    constructor
    · intro h
      have := congrFun (congrArg (pts P.e) h) 0
      rw [pts_along] at this
      simpa using this
    · intro h
      apply pts_inj
      funext j
      rw [pts_along]
      have hj : j = 0 := Fin.fin_one_eq_zero j
      subst hj
      simpa using h
  refine ⟨cechPt P.e n (y 0 ≫ P.e) y hy, fun i => (key _ i).2 (by rw [pts_cechPt]), ?_⟩
  intro z hz
  apply pts_inj
  rw [pts_cechPt]
  funext i
  exact (key z i).1 (hz i)
end UpperTheory
