-- Prove2me | Theorems.hex_35.hex_38.Thm_PositivityTheory_Rg_Rs_C3_Fl_iota_leviEmb
-- name    : PositivityTheory.Rg.Rs.C3.Fl.iota_leviEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:36.45266+00:00
-- url     : https://prove2.me/theorems/353839a1-97de-5d8d-b81f-521d30a5de3c
-- title:
--   Fl: iota levi Emb
-- statement:
--   The Fl construction uses the iota levi Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L102-L107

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
variable {c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)

theorem PositivityTheory.Rg.Rs.C3.Fl.iota_leviEmb (x : ∀ i, GL (Fin (n i)) (w.adicCompletion E)) :
    iota N w (leviEmb (w.adicCompletion E) (stdBlocks n h) x) =
      leviEmb (Ad E) (stdBlocks n h) fun i => iota (n i) w (x i) := by sorry
