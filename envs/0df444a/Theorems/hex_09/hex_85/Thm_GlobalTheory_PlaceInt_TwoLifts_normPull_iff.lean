-- Prove2me | Theorems.hex_09.hex_85.Thm_GlobalTheory_PlaceInt_TwoLifts_normPull_iff
-- name    : GlobalTheory.PlaceInt.TwoLifts.normPull_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:20:17.431052+00:00
-- url     : https://prove2.me/theorems/0985dd2d-2ffb-5f6e-9779-1dbb63ed961f
-- title:
--   Two Lifts: norm Pull iff
-- statement:
--   The Two Lifts construction uses the norm Pull iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricTranslatesMultiplicationPullbackDescrip.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricTranslatesMultiplicationPullbackDescrip.lean#L35-L48

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd zCast)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TwoLifts
variable {X : Scheme.{0}} (A : Over X) [GrpObj A] [IsCommMonObj A] (L : RigLB A)

theorem GlobalTheory.PlaceInt.TwoLifts.normPull_iff (N : ℕ) {T : Over X} (s : LB.Sec (LPow A L.L 1 T))
    (s₁ : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)) :
    IsNormPull A L (mulA A N) ((N : ℤ) ^ 2) 1 s s₁ ↔
    ∃ (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, (mulA A N).left] ![(N : ℤ) ^ 2, -1]))
      (α : LB.Gen (LB.LinComb L.L (K := Fin 2) ![(snd T A).left, (snd T A ^ N).left] ![(N : ℤ) ^ 2, -1])),
      α₀.IsGen ∧ IsNormMul A L.L L.rig N α₀ ∧
      LB.Gen.Corr L.L _ _ _ _ α (LB.pullGen L.L _ _ α₀ (snd T A).left) ∧
      IsTwistPull A L.L (mulT A T N) (snd T A ^ N) (lift_snd _ _) ((N : ℤ) ^ 2) 1 α s s₁ := by sorry
