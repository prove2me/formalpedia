-- Prove2me | Theorems.hex_47.hex_92.Thm_GlobalTheory_OrbAct_act_base_iff
-- name    : GlobalTheory.OrbAct.act_base_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:24:17.140879+00:00
-- url     : https://prove2.me/theorems/4792862a-9643-5d2f-ba05-e1a4312ea390
-- title:
--   Orb Act: act base iff
-- statement:
--   The Orb Act construction uses the act base iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnitaryOrbitActionTransitiveWithStabilizer.lean#L126-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnitaryOrbitActionTransitiveWithStabilizer.lean#L126-L134

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFramesSameGramOneUnitaryOrbitStatement
import Definitions.hex_49.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizer
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.OrbAct
variable {D : D7}
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {W : HSp D} {x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E}

theorem GlobalTheory.OrbAct.act_base_iff (hx : IsBase W x₀) (γ : (NFlagQ V d.e).prod (GQ W)) :
    act d hx γ (base hx) = base hx ↔ (rat x₀ : Mx D W.rank ρ) ⬝ blockX d γ.1.1.1 = mt W γ.1.2 ⬝ rat x₀ := by sorry
