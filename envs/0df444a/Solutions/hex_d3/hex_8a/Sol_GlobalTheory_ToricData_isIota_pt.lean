-- Prove2me | solution 1 for GlobalTheory.ToricData.isIota_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T14:46:59.884918+00:00
-- url     : https://prove2.me/submissions/9d6a9fb5-d5f4-460b-9729-4cb7e1b4c3f5

import Mathlib
import Definitions.hex_51.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PsiWeightZeroLinearCombination
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_ToricData_pullTop_unitOn
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.Inh ReciprocityTheory.ChartRestriction.G.Out.InhTate ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ToricData
variable {K : Type} [CommRing K] [IsDomain K] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
variable (q : X → (FractionRing K)ˣ) (F : Type) [Field F] [Algebra (FractionRing K) F]
namespace GlobalTheory.ToricData
theorem _root_.solution (y : X) (t) : GtPtF.IsIota (D := toricPre K X q) y (pt q F t) ↔
    ∀ χ, (t (Multiplicative.ofAdd χ) : F) = algebraMap (FractionRing K) F (polar q y χ) :=
  (and_iff_right (toUnit_unique _ _)).trans (forall_congr' fun (χ : X) =>
    (corr_iff_eq (pt_isConst q F t χ)
      ((isConst_pullGen (tau_isConst q y χ) (jFK (R := K) F)).of_eq (pullTop_unitOn _ _))).trans
      (unitOn_inj.trans Units.ext_iff))
end GlobalTheory.ToricData
