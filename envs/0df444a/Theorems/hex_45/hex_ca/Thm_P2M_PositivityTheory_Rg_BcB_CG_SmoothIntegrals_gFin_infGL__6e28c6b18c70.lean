-- Prove2me | Theorems.hex_45.hex_ca.Thm_P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_gFin_infGL__6e28c6b18c70
-- name    : P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_gFin_infGL__6e28c6b18c70
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:08:02.482557+00:00
-- url     : https://prove2.me/theorems/45cae90d-8d74-5af0-a272-6f523039e771
-- title:
--   P2 M Positivity Theory Rg Bc B CG Smooth Integrals g Fin inf GL  6e28c6b18c70: P2 M Positivity Theory Rg Bc B CG Smooth Integrals g Fin inf GL  6e28c6b18c70
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Smooth Integrals g Fin inf GL  6e28c6b18c70 construction uses the P2 M Positivity Theory Rg Bc B CG Smooth Integrals g Fin inf GL  6e28c6b18c70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmooth.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmooth.lean#L51-L51

import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_71.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_gFin_infGL__6e28c6b18c70 (u : GL (Fin n) (Cinf E)) : gFin (infGL E n u) = 1 := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«SmoothIntegrals».«gFin_infGL₀» := P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_gFin_infGL__6e28c6b18c70
