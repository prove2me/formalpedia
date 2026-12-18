-- Prove2me | Theorems.hex_47.hex_ba.Thm_GlobalTheory_Poinc_Sep_Coef_exists_psi_gen
-- name    : GlobalTheory.Poinc.Sep.Coef.exists_psi_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:00:46.364484+00:00
-- url     : https://prove2.me/theorems/47ba217a-475c-5359-bf9c-0c8396088af3
-- title:
--   Coef: exists psi gen
-- statement:
--   The Coef construction uses the exists psi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenOfIsoRel.lean#L611-L653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenOfIsoRel.lean#L611-L653

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT GlobalTheory.UT.SymFrame
variable {V V₁ W₀ : Type} [CommRing V] [IsDomain V] [CommRing V₁] [IsDomain V₁] [CommRing W₀]
  (W : Matrix (Fin 8) (Fin 8) ℤ) (ρ : V →+* V₁) (Q : Data V) (D : DegPre V₁)
  (pr : Fin 8 → (D.P.A ⟶ (Over.pullback (spMap ρ)).obj Q.B)) (B₀ : Over (Sp W₀)) [GrpObj B₀] [IsCommMonObj B₀]
  (β₂ : (G2 Q.B).left ⟶ (G2 B₀).left)

theorem GlobalTheory.Poinc.Sep.Coef.exists_psi_gen {M₀ : LB B₀.left} (hM₀ : M₀.IsLB) {β : Q.B.left ⟶ B₀.left} (hsq : IsSquare β β₂)
    (u : LB.Iso D.P.L (LB.LinComb M₀ (piB ρ Q D pr B₀ β₂) (exB W))) (hu : u.IsGen)
    (g : Sp V₁ ⟶ Sp W₀) (c : 𝟙_ (Over (Sp V₁)) ⟶ D.P.A) (c₀ : Fin 8 → (𝟙_ (Over (Sp W₀)) ⟶ B₀))
    (hc : ∀ a, c.left ≫ (pr a).left ≫ pullback.fst Q.B.hom (spMap ρ) ≫ β = g ≫ (c₀ a).left)
    (τ₁ : ∀ a b, LB.Gen (LB.LinComb M₀ (lamPts (c₀ a) (c₀ b)) negε)) (hτ : ∀ a b, (τ₁ a b).IsGen) :
    ∃ t : LB.Gen (LB.LinComb D.P.L (K := PUnit) (fun _ => c.left) (fun _ => -1)), t.IsGen ∧
      ∀ (T : Over (Sp V₁)) (z : T.left) J J₀, Good D.P.L z J → Good M₀ z J₀ →
        val t (toUnit T).left z J = om u z J J₀ (toUnit T ≫ c).left * ∏ a, ∏ b, val (τ₁ a b) (T.hom ≫ g) z J₀ ^ W a b := by sorry
