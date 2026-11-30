-- Prove2me | solution 1 for GlobalTheory.AbSquare.square_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:35.183804+00:00
-- url     : https://prove2.me/submissions/436fbbfb-a3f9-4b77-bcb6-e4b3535ab1a0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Theorems.hex_e9.hex_a4.Thm_GlobalTheory_AbSquare_exists_gen_square
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbSquare
namespace GlobalTheory.AbSquare
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
    (hL : L.IsLB) (t : LB.Gen (Theta G L)) (ht : t.IsGen) (T : Over S) (x y : T ⟶ G) (p : T.left) :
    ∃ V : T.left.Opens, p ∈ V ∧ ∃ c : LB.Gen ((LB.LinComb L (K := Fin 4)
      ![(translPt G (x * y)).left, (snd T G).left, (translPt G x).left, (translPt G y).left]
      ![1, 1, -1, -1]).pull ((fst T G).left ⁻¹ᵁ V).ι), c.IsGen := by
  let χ : Fin 4 → (T.left ⟶ G.left) := ![(x * y).left, x.left, y.left, (1 : T ⟶ G).left]
  choose i hi using fun k => exists_chart hL (χ k p)
  refine ⟨LB.wchart L χ i, Set.mem_iInter.2 hi, ?_⟩
  let W := (fst T G).left ⁻¹ᵁ LB.wchart L χ i
  let ρ : overRes (T := T ⊗ G) W ⟶ T ⊗ G := overResι W
  have e : ∀ k, (![((ρ ≫ fst T G ≫ x) * (ρ ≫ fst T G ≫ y)).left, (ρ ≫ fst T G ≫ x).left,
      (ρ ≫ fst T G ≫ y).left, (1 : overRes (T := T ⊗ G) W ⟶ G).left] k) = W.ι ≫ (fst T G).left ≫ χ k := by
    intro k
    fin_cases k
    · show _ = (ρ ≫ fst T G ≫ (x * y)).left
      rw [MonObj.comp_mul, MonObj.comp_mul]; rfl
    · rfl
    · rfl
    · show _ = (ρ ≫ fst T G ≫ (1 : T ⟶ G)).left
      rw [MonObj.comp_one, MonObj.comp_one]; rfl
  obtain ⟨u, hu⟩ := exists_gen_square hL t ht (ρ ≫ fst T G ≫ x) (ρ ≫ fst T G ≫ y) (ρ ≫ snd T G) i
    (fun k z => by
      rw [e k]
      exact Set.mem_iInter.1 z.2 k)
  refine gen_chartPull (chartPullOut L _ _ _ _ fun k => ?_) u hu
  have tr : ∀ w : T ⟶ G, (ρ ≫ fst T G ≫ w) * (ρ ≫ snd T G) = ρ ≫ translPt G w := fun w =>
    (MonObj.comp_mul ρ (fst T G ≫ w) (snd T G)).symm
  fin_cases k
  · show _ = (ρ ≫ translPt G (x * y)).left
    rw [← tr, MonObj.comp_mul, MonObj.comp_mul]; rfl
  · rfl
  · exact congrArg (fun q => q.left) (tr x)
  · exact congrArg (fun q => q.left) (tr y)
end GlobalTheory.AbSquare
