-- Prove2me | Theorems.hex_17.hex_91.Thm_GlobalTheory_ShiftUnitPart_exists_U
-- name    : GlobalTheory.ShiftUnitPart.exists_U
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:04.657836+00:00
-- url     : https://prove2.me/theorems/1791ca6d-74e7-56c1-a01a-28866de075d1
-- title:
--   Shift Unit Part: exists U
-- statement:
--   The Shift Unit Part construction uses the exists U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShiftedSectionDivMonomialOverChart.lean#L76-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShiftedSectionDivMonomialOverChart.lean#L76-L133

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChartStatement
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftedSectionDivMonomialOverChart
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShiftUnitPart
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] (Q : DegPre R)

theorem GlobalTheory.ShiftUnitPart.exists_U (e : ℕ) (mu α : Q.X) {Kv : Type} [Fintype Kv]
    {φv : Kv → ((𝟙_ (Over (Spec (CommRingCat.of R)))).left ⟶ Q.P.A.left)} {εv : Kv → ℤ}
    (v : LB.Gen (LB.LinComb Q.P.L φv εv)) (hv : v.IsGen)
    (hF : ∀ (U : Type) [CommGroup U] (h : ((𝟙_ (Over (Spec (CommRingCat.of R)))).left ⟶ Q.P.A.left) → U),
      ∏ i, h (φv i) ^ εv i = (h (cP Q _ (mu + α)).left)⁻¹ * h (cP Q _ mu).left * h (cP Q _ α).left *
        (h (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Q.P.A).left)⁻¹ * (h (cP Q _ mu).left ^ e)⁻¹ *
        h (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Q.P.A).left ^ e)
    (σ : Q.SecB e α) :
    ∃ σ₁u : Q.SecB e (α + e • mu), ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ Q.P.A) (z : T.left)
      (J : (T.left ⟶ Q.P.A.left) → Q.P.L.ι), Good Q.P.L z J →
      sval σ₁u ρ.left z J = sval σ (ρ ≫ (𝟙 Q.P.A * cP Q _ mu)).left z J *
        (cubN (cubV Q.cub z J) e (ρ ≫ cP Q _ α) (ρ ≫ cP Q _ mu) ρ *
          (cubV Q.cub z J (ρ ≫ cP Q _ α) ρ (ρ ≫ cP Q _ mu))⁻¹ * val v (ρ ≫ toUnit _).left z J).val := by sorry
