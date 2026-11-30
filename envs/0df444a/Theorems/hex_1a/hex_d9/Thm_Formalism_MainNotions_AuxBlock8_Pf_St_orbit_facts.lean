-- Prove2me | Theorems.hex_1a.hex_d9.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_orbit_facts
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.orbit_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:23.938177+00:00
-- url     : https://prove2.me/theorems/1ad95dcf-cf01-5fe5-a0f1-cc52b05c8335
-- title:
--   St: orbit facts
-- statement:
--   The St construction uses the orbit facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L471-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L471-L495

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.St.orbit_facts (X : Inst D L) {K : Consts} {C31 C bo : ℝ} (A1 : adm1 D L X C31) (hC31 : 0 < C31)
    (Nn : NumStar D L K C31 C bo) {p : ℕ} (hcand : Cand D L K p) {t0 : HH D} (ht0 : t0 ∈ goodReps X p) :
    (1 : ℝ) ≤ (Nv X p t0 : ℝ) ∧
    (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ (Nv X p t0 : ℝ) * (C31 * Real.log L.sc.x) ∧
    (addOrderOf (hP D p) : ℝ) ≤ (Nv X p t0 : ℝ) * (C31 * Real.log L.sc.x / L.sc.delta1) := by sorry
