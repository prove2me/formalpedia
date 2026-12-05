-- Prove2me | Theorems.hex_11.hex_a6.Thm_GlobalTheory_LiftIdeal_liftI_props
-- name    : GlobalTheory.LiftIdeal.liftI_props
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:25:46.260491+00:00
-- url     : https://prove2.me/theorems/11a633ea-f9f2-51af-b218-bc3b3b514385
-- title:
--   Lift Ideal: lift I props
-- statement:
--   The Lift Ideal construction uses the lift I props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlacesProductIdealProperOddCoprime.lean#L86-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlacesProductIdealProperOddCoprime.lean#L86-L114

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsConjPlOfIdemSum
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesProductIdealProperOddCoprime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LiftIdeal
open GlobalTheory.LiftLevel

theorem GlobalTheory.LiftIdeal.liftI_props : ∀ (D : D7) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D), Pg.Nonempty →
    (∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) → IsIdemSum e (Pg ∪ Q) →
    GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊤ ∧ GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊥ ∧
      IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (conjI (GlobalTheory.LiftLevel.liftI Pg Q)) ∧
      IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (Ideal.span {2}) := by sorry
