-- Prove2me | Theorems.hex_3e.hex_48.Thm_GlobalTheory_NormSum_RatExtend_pull_Wd
-- name    : GlobalTheory.NormSum.RatExtend.pull_Wd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:02:18.437868+00:00
-- url     : https://prove2.me/theorems/3e484419-2c48-5c48-857f-7e882513036c
-- title:
--   Rat Extend: pull Wd
-- statement:
--   The Rat Extend construction uses the pull Wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OmEqPullOfVacuum.lean#L182-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OmEqPullOfVacuum.lean#L182-L205

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RatExtend
variable {D : D7}

theorem GlobalTheory.NormSum.RatExtend.pull_Wd {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {γ : Matrix (Fin N) (Fin N) D.host.E}
    {γ' : Matrix (Fin N') (Fin N') D.host.E} (h : γ * (γ.map D.host.conj).transpose = 1)
    (h' : γ' * (γ'.map D.host.conj).transpose = 1) (z : Matrix (Fin N') (Fin N) D.host.E) (G : VC D N N' → ℂ) :
    pull D (tor0 D cc δ) γ γ' (Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z) G) =
      Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ (γ' * z * (γ.map D.host.conj).transpose))
        (pull D (tor0 D cc δ) γ γ' G) := by sorry
