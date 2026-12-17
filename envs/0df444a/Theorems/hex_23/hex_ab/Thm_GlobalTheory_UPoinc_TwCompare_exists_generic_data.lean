-- Prove2me | Theorems.hex_23.hex_ab.Thm_GlobalTheory_UPoinc_TwCompare_exists_generic_data
-- name    : GlobalTheory.UPoinc.TwCompare.exists_generic_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:09:39.718927+00:00
-- url     : https://prove2.me/theorems/23abdea6-70a9-548e-be80-b15b732be372
-- title:
--   Tw Compare: exists generic data
-- statement:
--   The Tw Compare construction uses the exists generic data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L193-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L193-L249

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TwCompare
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam

theorem GlobalTheory.UPoinc.TwCompare.exists_generic_data {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real)
    {P₀ : PolAV (Sp Ω)} {a : P₀.A.left ⟶ ρ.P.A.left} (hp : IsGrpPullback P₀.A ρ.P.A (spMap S.R.val.toRingHom) a)
    (lb : LBIso P₀.L (ρ.P.L.pull a)) {X : S.Gam → (baseOver (Sp Ω) ⟶ P₀.A)}
    (hX : ∀ b, (X b).left ≫ a = spMap S.R.val.toRingHom ≫ (ρ.pt b).left) (hpow : ∀ (n : ℕ) b, X (n • b) = X b ^ n) :
    ∃ (rig : LB.Gen (P₀.L.pull (eSec P₀.A)))
      (τ : ∀ b, LB.Gen (LB.LinComb P₀.L (Y := (baseOver (Sp Ω)).left) (K := Fin 1) (fun _ => (X b).left) (fun _ => 1)))
      (θ : LB.Sec (LPow P₀.A P₀.L 1 (baseOver (Sp Ω))))
      (α : LB.Gen (LB.LinComb P₀.L (K := Fin 2)
        ![(snd (baseOver (Sp Ω)) P₀.A).left, (snd (baseOver (Sp Ω)) P₀.A ^ (ρ.n ^ ρ.k)).left] ![(S.N : ℤ), -1])),
      α.IsGen ∧ (∀ b, IsTorsFrame P₀ rig (S.r * S.N) (X b) (τ b)) ∧
      (∀ b, IsValueAt P₀.A P₀.L 1 θ (X b) (τ b) (fn (S.th b))) ∧
      LB.Gen.Corr P₀.L _ _ _ _ (LB.pullGen P₀.L _ _ α (ptSecT P₀.A 1).left)
        (rigT P₀.A P₀.L rig (baseOver (Sp Ω)) ((S.N : ℤ) - 1)) ∧
      ∀ (t : S.Gam) (U : ThetaGrp P₀.A P₀.L S.N (baseOver (Sp Ω))), SymLift P₀.A P₀.L S.N S.N (X (S.r • t)) U →
        ∀ (h : S.Gam) (z : (baseOver (Sp Ω)).left) J, Good P₀.L z J →
          (tval U (ptSecT P₀.A (X h)).left z J).val * ((val α (ptSecT P₀.A (X (S.r • t) * X h)).left z J).val *
            VVRank.sv P₀.A θ (ptSecT P₀.A ((X (S.r • t) * X h) ^ (ρ.n ^ ρ.k))).left z J) =
          gs (𝟙 _) z ⊤ (fn (∑ j, algebraMap o Ω (S.ρ t j ρ.i₀) * S.ev h j)) * (val (τ h) (𝟙 _) z J ^ S.N).val := by sorry
