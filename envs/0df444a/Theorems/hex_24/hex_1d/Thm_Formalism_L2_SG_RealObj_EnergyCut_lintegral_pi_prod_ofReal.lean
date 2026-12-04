-- Prove2me | Theorems.hex_24.hex_1d.Thm_Formalism_L2_SG_RealObj_EnergyCut_lintegral_pi_prod_ofReal
-- name    : Formalism.L2.SG.RealObj.EnergyCut.lintegral_pi_prod_ofReal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:55.752976+00:00
-- url     : https://prove2.me/theorems/241d8f4a-b016-5885-aba4-01f5a05657c9
-- title:
--   Energy Cut: lintegral pi prod of Real
-- statement:
--   The Energy Cut construction uses the lintegral pi prod of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyCut.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyCut.lean#L146-L150

import Mathlib
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.RealObj.EnergyCut.lintegral_pi_prod_ofReal {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] (μ : ι → Measure E)
    [∀ i, SigmaFinite (μ i)] (f : ι → E → ℝ) (hf0 : ∀ i x, 0 ≤ f i x) (hfm : ∀ i, Measurable (f i))
    (hfin : ∀ i, ∫⁻ y, ENNReal.ofReal (f i y) ∂(μ i) ≠ ⊤) :
    ∫⁻ x, ∏ i, ENNReal.ofReal (f i (x i)) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, ENNReal.ofReal (f i y) ∂(μ i) := by sorry
