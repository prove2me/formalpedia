-- Prove2me | Theorems.hex_45.hex_ba.Thm_GlobalTheory_FamWtZero_exists_inv_zero
-- name    : GlobalTheory.FamWtZero.exists_inv_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:02.928427+00:00
-- url     : https://prove2.me/theorems/45bac05a-905a-532d-92b4-8e9846abbb00
-- title:
--   Fam Wt Zero: exists inv zero
-- statement:
--   The Fam Wt Zero construction uses the exists inv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqZeroOfSval.lean#L94-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqZeroOfSval.lean#L94-L124

import Mathlib
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_99.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralFamilyPrescribedTermUnitAtPrime
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamWtZero
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.FamIntAt
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.FamWtZero.exists_inv_zero {I : Ideal R} (D : DegData R I) :
    ∃ Φ : LB.Sec (LB.LinComb D.toPre.P.L (Y := Spec (CommRingCat.of R)) (K := PUnit) (fun _ => (D.toPre.c 0).left)
      (fun _ => - -1)),
      ∀ (T : Over (Spec (CommRingCat.of R))) (σ : T ⟶ TF (R := R) (FractionRing R)) (z : T.left) (J),
        Good D.toPre.P.L z J → sval Φ ((σ.left ≫ jFK (R := R) (FractionRing R)) ≫ jK R) z J =
          ((val (D.toPre.psi 0) (σ.left ≫ jFK (R := R) (FractionRing R)) z J)⁻¹).val := by sorry
