-- Prove2me | Theorems.hex_45.hex_cf.Thm_P2M_Formalism_MainNotions_KFiniteLowUnitary_conj_mem_Kset__c0304312b054
-- name    : P2M_Formalism_MainNotions_KFiniteLowUnitary_conj_mem_Kset__c0304312b054
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:03:56.557358+00:00
-- url     : https://prove2.me/theorems/45cfc3cc-3554-5930-9941-e006bea648af
-- title:
--   P2 M Formalism Main Notions KFinite Low Unitary conj mem Kset  c0304312b054: P2 M Formalism Main Notions KFinite Low Unitary conj mem Kset  c0304312b054
-- statement:
--   The P2 M Formalism Main Notions KFinite Low Unitary conj mem Kset  c0304312b054 construction uses the P2 M Formalism Main Notions KFinite Low Unitary conj mem Kset  c0304312b054 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KFinOfLowUnitH.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KFinOfLowUnitH.lean#L21-L54

import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KFiniteLowUnitary
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants Formalism.MainNotions.DiscreteSeriesInnerProducts Formalism.MainNotions.CayleySignature Formalism.MainNotions.S.UnitaryLevelOperators
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_Formalism_MainNotions_KFiniteLowUnitary_conj_mem_Kset__c0304312b054 {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : IsCayleyU k r ε P) {g : Mat k r}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) (hgu : g ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ) :
    P * g * P⁻¹ ∈ Formalism.REAL.Kset ε := by sorry

alias «Formalism».«MainNotions».«KFiniteLowUnitary».«conj_mem_Kset'» := P2M_Formalism_MainNotions_KFiniteLowUnitary_conj_mem_Kset__c0304312b054
