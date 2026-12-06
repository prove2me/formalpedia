-- Prove2me | Theorems.hex_3a.hex_17.Thm_PositivityTheory_Rg_Rs_InductionInStages_tw_slice_mem
-- name    : PositivityTheory.Rg.Rs.InductionInStages.tw_slice_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:51.35973+00:00
-- url     : https://prove2.me/theorems/3a1705f9-b59e-59c8-9426-2bd43ca6a319
-- title:
--   Induction In Stages: tw slice mem
-- statement:
--   The Induction In Stages construction uses the tw slice mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesC.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesC.lean#L21-L31

import Definitions.hex_20.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesB
import Definitions.hex_17.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesC
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InductionInStages
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a d N : ℕ}

theorem PositivityTheory.Rg.Rs.InductionInStages.tw_slice_mem {h : ∑ _ : Fin d, a = N} {fam : Fin d → CuspSub E a} {z : ℂ} {F : Sm E N}
    (hF : F ∈ tw (indForms h fam) z) :
    (fun m : Fin d → GA E a => F.1 (leviEmb (Ad E) (stdBlocks (fun _ : Fin d => a) h) m)) ∈
      tensorForms (n := fun _ => a) (fun b => (fam b).twist (Model.absC E z)) := by sorry
