-- Prove2me | Theorems.hex_3d.hex_bd.Thm_PositivityTheory_Rg_Rs_C3_Fl_awayPart_mul_iota_wPart
-- name    : PositivityTheory.Rg.Rs.C3.Fl.awayPart_mul_iota_wPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:53.149855+00:00
-- url     : https://prove2.me/theorems/3dbddd87-d6cd-5a7d-9b05-9d13ad7f8c25
-- title:
--   Fl: away Part mul iota w Part
-- statement:
--   The Fl construction uses the away Part mul iota w Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L88-L89

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}

theorem PositivityTheory.Rg.Rs.C3.Fl.awayPart_mul_iota_wPart (g : GA E N) : awayPart N w g * iota N w (wPart N w g) = g := by sorry
