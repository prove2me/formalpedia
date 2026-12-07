-- Prove2me | solution 1 for GlobalTheory.Vert.Model.toQ_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:07.550695+00:00
-- url     : https://prove2.me/submissions/4a6c42f8-a134-46a6-8731-ce958d43a14f

import Mathlib
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Theorems.hex_ef.hex_15.Thm_GlobalTheory_Vert_Model_divisorOfPrime_eq_ramificationIdx_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_34.hex_1b.Thm_GlobalTheory_Vert_Model_div_eq_addVal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
open Formalism.BasicNotions.DV (ITh FPair)
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
variable {O} (Z : Model O)
variable {Z}
variable (Z) (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
namespace GlobalTheory.Vert.Model
theorem _root_.solution (g : O) (hg : g ≠ 0) : toQ (Z.div g hg) =
    (((IsDiscreteValuationRing.addVal O g).toNat : ℚ) / ramIdx O p) • toQ (Z.divP p) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [Z.divisorOfPrime_eq_ramificationIdx_smul p hϖ, Z.div_eq_addVal_smul hϖ, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (ramIdx_ne_zero O p))]
end GlobalTheory.Vert.Model
