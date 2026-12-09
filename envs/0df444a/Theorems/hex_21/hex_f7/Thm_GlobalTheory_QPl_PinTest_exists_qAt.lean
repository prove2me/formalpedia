-- Prove2me | Theorems.hex_21.hex_f7.Thm_GlobalTheory_QPl_PinTest_exists_qAt
-- name    : GlobalTheory.QPl.PinTest.exists_qAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:34:48.05313+00:00
-- url     : https://prove2.me/theorems/21f7b623-8fe0-51c9-af59-ffe982e0372a
-- title:
--   Pin Test: exists q At
-- statement:
--   The Pin Test construction uses the exists q At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/InfiniteQAtOfIs.lean#L349-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/InfiniteQAtOfIs.lean#L349-L456

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToOneSpherical
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_6b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAllStatement
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_InfiniteQAtOfIs
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinTest
open GlobalTheory.QPl.Model
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 2000000

theorem GlobalTheory.QPl.PinTest.exists_qAt (v : VCom c) (χ : ℕ → (AE D)ˣ →* Circle) (q : GlobalTheory.FinPl.SplitPt D k) (unit : q.UnitAA) {ψk : AddChar k Circle}
    (hk : (ofSplit q).IsChar c.ψ ψk) (hc : HasConductor ψk 1) (μ : ℕ → kˣ →* ℂˣ)
    (hμ : ∀ j, j < D.R.m → (ofSplit q).IsComp (χ j)⁻¹ (μ (j + 1)) ∧ IsUnram (μ (j + 1))) (hL : c.Lz.rank = 1)
    (hτ : ∀ j h, v.τ j h ≠ 0)
    (lB : ∀ j ρ h (F : GlobalTheory.LocMod.Frame k (c.V j).rank (Fin (c.X j).rank ⊕ Fin (2 * ρ + 1))),
      (ofSplit q).IsBesFrame (c.B j ρ h) ((ofSplit q).xi ^ (j / 2)) (Frame.ofGL 1) F → Spans q F (v.N j))
    (lJ : ∀ j ρ h (F : GlobalTheory.LocMod.Frame k (c.V (j + 1)).rank (Fin (c.X (j + 1)).rank ⊕ Fin (2 * ρ))),
      (ofSplit q).IsJacFrame (c.J j ρ h) ((ofSplit q).xi ^ (j / 2)) ((ofSplit q).hz (c.B j ρ h)) (Frame.ofGL 1) F →
        Spans q F (v.N (j + 1)))
    (latT : Spans q (Frame.ofGL 1) v.NT) : ∃ Q : QAt v χ, Q.q.v = q.v ∧ IsSphAt Q := by sorry
