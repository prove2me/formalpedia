-- Prove2me | Theorems.hex_3e.hex_44.Thm_Ad3_R_rs_asm
-- name    : Ad3.R.rs_asm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:25.809785+00:00
-- url     : https://prove2.me/theorems/3e44bef8-3c6e-5db6-9796-8ce8ee211f87
-- title:
--   R: rs asm
-- statement:
--   The R construction uses the rs asm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/VerticalStrips/RsAsm.lean#L5-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/VerticalStrips/RsAsm.lean#L5-L130

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b6.hex_b6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_RsAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.R

theorem Ad3.R.rs_asm
    (pA1 : A1)
    (pA2 : A2)
    (pA4 : A4)
    (pA3 : A2 → A4 → A3)
    (pA5 : A2 → A5)
    (pA6 : A1 → A3 → A4 → A5 → A6)
    (pA7 : A2 → A7)
    (pA8 : A7 → A8)
    (pA9g : LocalGammaFunctionalEquation)
    (pA9 : A1 → A6 → A8 → LocalGammaFunctionalEquation → A9)
    (pA10 : Loc2 → A10)
    (pA11 : Loc2 → A10 → A11)
    (pullbackOneCochains : C1)
    (pullbackZeroCochains : C0)
    (pU1 : C1 → U1)
    (pU0 : C1 → U0)
    (pM1 : A2 → C1 → M1)
    (pM0 : A2 → C1 → M0)
    (pE4 : Loc2 → E4)
    (pU2 : U2)
    (pB0 : B0)
    (pD0 : D0)
    (pG0 : D0 → G0)
    (pG1a : G1a)
    (pG1 : G1a → G1)
    (pG2a : G2a)
    (pG2b : G2b)
    (pG2c : G2b → G2c)
    (pG3a : G3a)
    (pG3 : G2a → G2b → G3a → G3)
    (pG4a : AdelicThetaPoissonSummation)
    (pG4 : G1a → G3 → AdelicThetaPoissonSummation → G4)
    (pG5 : G2c → G3 → G3a → G5)
    (lower_index_pair_unique : B0 → E1)
    (pE2 : B0 → E2)
    (pE3 : B0 → E3)
    (pGS : GS)
    (pFT : B0 → FT)
    (pE5 : E5)
    (deRhamH1Pullback : B0 → E2 → H1)
    (pF0 : B0 → F0)
    (pF0b : B0 → F0b)
    (pF1 : B0 → F1)
    (pF1b : B0 → AutomorphicLevelEquivariance)
    (pF3a : B0 → HeckeSumLocalTranslates)
    (pF3 : B0 → C0 → C1 → F0b → F1 → AutomorphicLevelEquivariance → HeckeSumLocalTranslates → F3)
    (pF2 : F2)
    (pF5 : B0 → F5)
    (pF4 : B0 → C1 → U2 → G0 → G1 → F0b → F1 → F2 → F3 → F5 → F4)
    (pF6 : F6)
    (pF6c : B0 → ConstantTermVanishingAlt)
    (pF7 : Loc2 → B0 → U0 → U1 → M0 → M1 → F0b → F1 → F2 → F3 → F4 → F7)
    (goodProjectorSmallestSpaceForms : B0 → M0 → F3 → E0)
    (pE6a : Loc2 → B0 → A10 → M0 → E4 → E0 → E1 → E2 → UnramifiedEulerProductIntegral)
    (pE6 : Loc2 → B0 → A10 → E2 → E3 → E5 → UnramifiedEulerProductIntegral → F2 → E6)
    (pG6 : B0 → C1 → G1 → F0b → F1 → F3 → F5 → G6)
    (pX0 : B0 → A1 → G0 → G2a → G4 → G5 → GS → FT → F2 → F5 → F6 → ConstantTermVanishingAlt → E6 → G6 → X0)
    (pX1g : RealPlaceGammaFactors)
    (pX1a : HalfPlaneAnalyticIdentities)
    (permutedRowProductSplitSum : Loc2 → B0 → A9 → LocalGammaFunctionalEquation → A10 → A11 → H1 → F0b → F1 → X0 → RealPlaceGammaFactors → HalfPlaneAnalyticIdentities → X1)
    (pTop : B0 → F0 → F1 → F7 → X1 → RS) :
    Loc2 → RS := by sorry
