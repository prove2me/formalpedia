-- Prove2me | solution 1 for GlobalTheory.RedQuot.ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:24:41.776483+00:00
-- url     : https://prove2.me/submissions/9ec96d89-00fa-4ad0-9ced-ff0d06cf7f51

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
import Theorems.hex_29.hex_d7.Thm_GlobalTheory_RedQuot_semi_mulBy
import Theorems.hex_81.hex_e6.Thm_GlobalTheory_RedQuot_smul_pow_app
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RedQuot
open WithConv Coalgebra Bialgebra
namespace GlobalTheory.RedQuot
theorem _root_.solution {p : ℕ} [Fact p.Prime] {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra R R₀]
    {G' G : PDivGroup p R} {G₀ : PDivGroup p R₀} (s : SemiHom (algebraMap R R₀) G₀ G)
    (s' : SemiHom (algebraMap R R₀) G₀ G') (ψ : G ⟶ G') (χ : G' ⟶ G) (m N : ℕ)
    (h1 : ∀ n a, s.app n (ψ.app n a) = s'.app n (Hom.app (((p : ℤ_[p]) ^ m) • 𝟙 G') n a))
    (h2 : ψ ≫ χ = ((p : ℤ_[p]) ^ N) • 𝟙 G) (n : ℕ) (a : G.A n) :
    s.app n (mulBy R (G.A n) (p ^ N) a) = mulBy R₀ (G₀.A n) (p ^ m) (s'.app n (χ.app n a)) := by
  have e2 : Hom.app (ψ ≫ χ) n a = mulBy R (G.A n) (p ^ N) a := by rw [h2, smul_pow_app]
  rw [← e2, comp_app]
  change s.app n (ψ.app n (χ.app n a)) = _
  rw [h1, smul_pow_app]
  exact semi_mulBy (s'.app n) _ _
end GlobalTheory.RedQuot
