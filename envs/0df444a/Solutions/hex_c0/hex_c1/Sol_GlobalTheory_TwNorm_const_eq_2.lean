-- Prove2me | solution 2 for GlobalTheory.TwNorm.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:28:34.57008+00:00
-- url     : https://prove2.me/submissions/72df3e18-fd2d-4c52-a9cd-78ccbe653a2d

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_e0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationBundleTrivialAbelianParStatement
import Definitions.hex_6c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFactorExistsUniqueConstMulIntegralGenerat
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInOfIsPowDeg
import Definitions.hex_ab.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedTwistedGeneratorOfFactor
import Theorems.hex_cc.hex_7c.Thm_GlobalTheory_KS_EpsDer_const_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
open GlobalTheory GlobalTheory.TwNorm
open GlobalTheory.TwFac
variable {R : Type} [CommRing R] [IsDomain R]
theorem _root_.solution {S : Type} [CommRing S] {u u₀ p t k k' G : Sˣ} {c r : S} {m : ℤ} (e₁ : u.val = c * u₀.val)
    (e₂ : u = p * t * k ^ m) (ht : t = 1) (hk : k = k') (e₃ : p.val = r * G.val) (e₄ : u₀ = G * k' ^ m) : c = r := by
  subst ht hk
  have h1 : (u:S) = (p:S) * ((k ^ m : Sˣ) : S) := by rw [e₂]; simp
  have h2 : (u₀:S) = (G:S) * ((k ^ m : Sˣ):S) := by rw [e₄]; simp
  rw [h1, h2, e₃] at e₁
  have h3 : r * ((G * k ^ m : Sˣ) : S) = c * ((G * k ^ m : Sˣ) : S) := by
    simp only [Units.val_mul]; rw [← e₁]; ring
  exact ((Units.mul_left_inj _).1 h3).symm
