-- Prove2me | Theorems.hex_28.hex_cd.Thm_GlobalTheory_TraceSmall_valuation_le_of_mem
-- name    : GlobalTheory.TraceSmall.valuation_le_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:38.236588+00:00
-- url     : https://prove2.me/theorems/28cd2ffa-de5d-5af4-b4fc-205844d061dd
-- title:
--   Trace Small: valuation le of mem
-- statement:
--   The Trace Small construction uses the valuation le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L47-L49

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Definitions.hex_2b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceIntegralOfSmallAtOtherPlaces
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped WithZero
open GlobalTheory GlobalTheory.TraceSmall

theorem GlobalTheory.TraceSmall.valuation_le_of_mem {L : Type} [Field L] [NumberField L] (la' : HeightOneSpectrum (𝓞 L)) {N : ℕ}
    {b : 𝓞 L} (hb : b ∈ la'.asIdeal ^ N) : la'.valuation L (b : L) ≤ WithZero.exp (-(N : ℤ)) := by sorry
