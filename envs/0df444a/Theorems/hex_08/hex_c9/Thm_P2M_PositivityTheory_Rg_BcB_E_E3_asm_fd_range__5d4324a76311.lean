-- Prove2me | Theorems.hex_08.hex_c9.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__5d4324a76311
-- name    : P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__5d4324a76311
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:37.005476+00:00
-- url     : https://prove2.me/theorems/08c9cf6a-3240-5d76-926d-59678cf78104
-- title:
--   P2 M Positivity Theory Rg Bc B E E3 asm fd range  5d4324a76311: P2 M Positivity Theory Rg Bc B E E3 asm fd range  5d4324a76311
-- statement:
--   The P2 M Positivity Theory Rg Bc B E E3 asm fd range  5d4324a76311 construction uses the P2 M Positivity Theory Rg Bc B E E3 asm fd range  5d4324a76311 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L85-L94

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__5d4324a76311 {ι : Type} (f : ι → H E a b → ℂ) (i : ι) (h₁ : ∀ i m₂, ∃ φ : Sm E a, φ.1 = fun x => f i (x, m₂))
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (slices₁ f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun y x => f i (x, y))) := by sorry

alias «PositivityTheory».«Rg».«BcB».«E».«E3».«asm».«fd_range₁» := P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__5d4324a76311
