-- Prove2me | Theorems.hex_16.hex_fe.Thm_P2M_PositivityTheory_EqVol_herm_mulVec__63fefc18f32a
-- name    : P2M_PositivityTheory_EqVol_herm_mulVec__63fefc18f32a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:27.55656+00:00
-- url     : https://prove2.me/theorems/16fe0774-0278-5098-b541-feee01b5a2d2
-- title:
--   P2 M Positivity Theory Eq Vol herm mul Vec  63fefc18f32a: P2 M Positivity Theory Eq Vol herm mul Vec  63fefc18f32a
-- statement:
--   The P2 M Positivity Theory Eq Vol herm mul Vec  63fefc18f32a construction uses the P2 M Positivity Theory Eq Vol herm mul Vec  63fefc18f32a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/RmulScalOne.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/RmulScalOne.lean#L175-L182

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates

theorem P2M_PositivityTheory_EqVol_herm_mulVec__63fefc18f32a {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (G P : Matrix (Fin r) (Fin r) E)
    (x y : Fin r → E) : herm G (P *ᵥ x) (P *ᵥ y) = herm (Pᵀ * G * P.map (ccH E)) x y := by sorry

alias «PositivityTheory».«EqVol».«herm_mulVec'» := P2M_PositivityTheory_EqVol_herm_mulVec__63fefc18f32a
