-- Prove2me | Theorems.hex_2d.hex_ef.Thm_GlobalTheory_TwV_PhiTLev_deco_mul_lev
-- name    : GlobalTheory.TwV.PhiTLev.deco_mul_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:20.219799+00:00
-- url     : https://prove2.me/theorems/2def3fa5-aa10-5327-b528-7a9d80b14808
-- title:
--   Phi TLev: deco mul lev
-- statement:
--   The Phi TLev construction uses the deco mul lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartDatumLevelPrimeInvariantMulLevel.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartDatumLevelPrimeInvariantMulLevel.lean#L14-L42

import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
import Definitions.hex_85.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatAtRep
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartDatumLevelPrimeInvariantMulLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.PhiTLev
set_option maxHeartbeats 2000000

theorem GlobalTheory.TwV.PhiTLev.deco_mul_lev : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    ∀ (j : ℕ) (hj : j ≤ D.R.m) (β : (St j hj).Ch) (x x₁ : UA D j hj) (κ : ((St j hj).K β).lev.U) p p₁,
      x₁.1 = x.1 * κ.1 → IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
      p₁.deco.1.N = p.deco.1.N ∧ ∀ P : t.Pr.vT (t.word u), ∀ y ∈ p.deco.1.at P.1, p₁.deco.1.f P y = p.deco.1.f P y) := by sorry
