-- Prove2me | Theorems.hex_0d.hex_ce.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_starAt_E
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.starAt_E
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:56:32.130898+00:00
-- url     : https://prove2.me/theorems/0dcede07-f91f-538a-82aa-28307dbc99a0
-- title:
--   St: star At E
-- statement:
--   The St construction uses the star At E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L696-L840
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L696-L840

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

theorem Formalism.MainNotions.AuxBlock8.Pf.St.starAt_E (X : Inst D L) {K : Consts} (hK : K.Nonneg) (P : ParameterChoice' D L) {C31 C bo : ℝ}
    (A1 : adm1 D L X C31) (hC31 : 0 < C31) (Nn : NumStar D L K C31 C bo) {a b : HH D → ℤ} (hW : InWin L a b)
    {p : ℕ} (hcand : Cand D L K p) (h0 : L.sc.p0 D.R.k ≤ (p : ℝ)) {t0 : HH D} (ht0 : t0 ∈ goodReps X p) {j : ℕ}
    (hj : j ∈ SizeData₂.lifts D) : StarAt X K C bo a b p j t0 := by sorry
