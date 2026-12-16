-- Prove2me | Theorems.hex_31.hex_72.Thm_GlobalTheory_GoodPos_level_norm
-- name    : GlobalTheory.GoodPos.level_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:12:06.896722+00:00
-- url     : https://prove2.me/theorems/3172bdd7-a768-5f6a-abe2-b173b0db061a
-- title:
--   Good Pos: level norm
-- statement:
--   The Good Pos construction uses the level norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLatticesGoodPositionAllPlaces.lean#L130-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLatticesGoodPositionAllPlaces.lean#L130-L153

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_83.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittProjAnisotropicMulVecLeviEq
import Definitions.hex_fb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSumFrame
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulColMul
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticesGoodPositionAllPlaces
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.GoodPos
variable {D : D7}
variable {c : Comm D} {v : VCom c} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} {o : TDat c k ι}

theorem GlobalTheory.GoodPos.level_norm (pre : PreT v o) (α m₀ : (AE D)ˣ) (h0 : ∀ j (h : j + 2 * 0 + 2 = D.R.m),
      (∀ x, x ∉ v.tP → IsU x ((m₀ : AE D) * cA D m₀ *
        incA D (star (c.bes j 0 h).ζ ⬝ᵥ (c.bes j 0 h).L.gram *ᵥ (c.bes j 0 h).ζ))) ∧
      (∀ i, valuation k ((o.p i).pr (incA D (star (c.bes j 0 h).ζ ⬝ᵥ (c.bes j 0 h).L.gram *ᵥ (c.bes j 0 h).ζ))) =
        valuation k ((o.q.1 : 𝒪[k]) : k))) (ρ : ℕ) : ∀ j (h : j + 2 * ρ + 2 = D.R.m),
      (∀ x, x ∉ v.tP → IsU x (((gam α ^ ρ * m₀ : (AE D)ˣ) : AE D) * cA D ((gam α ^ ρ * m₀ : (AE D)ˣ) : AE D) *
        incA D (star (c.bes j ρ h).ζ ⬝ᵥ (c.bes j ρ h).L.gram *ᵥ (c.bes j ρ h).ζ))) ∧
      (∀ i, valuation k ((o.p i).pr (incA D (star (c.bes j ρ h).ζ ⬝ᵥ (c.bes j ρ h).L.gram *ᵥ (c.bes j ρ h).ζ))) =
        valuation k ((o.q.1 : 𝒪[k]) : k)) := by sorry
