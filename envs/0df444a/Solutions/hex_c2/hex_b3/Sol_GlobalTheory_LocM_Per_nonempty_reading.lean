-- Prove2me | solution 1 for GlobalTheory.LocM.Per.nonempty_reading
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:04.017606+00:00
-- url     : https://prove2.me/submissions/115cdd86-4e34-4713-895b-92384aaa5664

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_5c.hex_1b.Thm_Formalism_L2_Pj_DatAt_beta_symm
import Theorems.hex_d2.hex_fb.Thm_GlobalTheory_DatAtCheck_betaAdd
import Theorems.hex_e5.hex_02.Thm_GlobalTheory_DatAtCheck_beta_balanced
import Theorems.hex_8f.hex_bc.Thm_GlobalTheory_DatAtCheck_coord_ne_zero
import Theorems.hex_12.hex_93.Thm_GlobalTheory_LocM_Per_beta_coord
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_LocM_Per_coord_ne
import Theorems.hex_11.hex_75.Thm_GlobalTheory_LocM_Per_exists_coord
import Theorems.hex_64.hex_e8.Thm_GlobalTheory_LocM_Per_exists_isBiTriv
import Theorems.hex_5e.hex_ab.Thm_GlobalTheory_LocM_Per_exists_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Per
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
theorem solution (hp : 1 < p) (A : DatAt Y P) : Nonempty (Reading A) := by
  letI := H.starRing
  have nz : ∀ {χ r}, PsiCoord A.U.D.toPre χ r → (A.f r : ↥C.S) ≠ 0 := fun h => DatAtCheck.coord_ne_zero A _ _ h
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_lift (C := ↥C.S) (A.beLin (DatAtCheck.betaAdd Y p)) p fun a b => by
    obtain ⟨r₁, h₁⟩ := exists_coord A (a + b)
    obtain ⟨r₂, h₂⟩ := exists_coord A a
    obtain ⟨r₃, h₃⟩ := exists_coord A b
    exact ⟨Units.mk0 _ (div_ne_zero (nz h₁) (mul_ne_zero (nz h₂) (nz h₃))), beta_coord A h₁ h₂ h₃⟩
  have hs : ∀ a b, t a b = t b a := fun a b => h₂ _ _ _ _ (A.beta_symm a b)
  have hb : ∀ (x : 𝓞 E) a b, t (x • a) b = t a (H.bar x • b) := fun x a b => h₂ _ _ _ _ (DatAtCheck.beta_balanced A x a b)
  obtain ⟨e, he, hv⟩ := exists_isBiTriv A.U.oD A.U.D.tau_bimult A.f (exists_coord A) (coord_ne A) t hs h₃ hb
    fun a b r₁ r₂ r₃ k₁ k₂ k₃ => by
      have hp' : (1 : ℝ) < p := by exact_mod_cast hp
      have e := neg_injective ((h₁ a b).symm.trans (beta_coord A k₁ k₂ k₃))
      have e' := Real.logb_injOn_pos hp' (norm_pos_iff.2 (t a b).ne_zero)
        (norm_pos_iff.2 (div_ne_zero (nz k₁) (mul_ne_zero (nz k₂) (nz k₃)))) e
      have n₂ := norm_ne_zero_iff.2 (nz k₂)
      have n₃ := norm_ne_zero_iff.2 (nz k₃)
      rw [e', norm_div, norm_mul]
      field_simp
  exact ⟨⟨e, he, t, hv, hs, h₃, hb, h₁⟩⟩
