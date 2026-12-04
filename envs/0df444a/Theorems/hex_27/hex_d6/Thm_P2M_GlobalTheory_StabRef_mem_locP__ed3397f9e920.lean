-- Prove2me | Theorems.hex_27.hex_d6.Thm_P2M_GlobalTheory_StabRef_mem_locP__ed3397f9e920
-- name    : P2M_GlobalTheory_StabRef_mem_locP__ed3397f9e920
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:52.139962+00:00
-- url     : https://prove2.me/theorems/27d67b0d-6b7e-55a7-9155-df21e780adb3
-- title:
--   P2 M Global Theory Stab Ref mem loc P  ed3397f9e920: P2 M Global Theory Stab Ref mem loc P  ed3397f9e920
-- statement:
--   The P2 M Global Theory Stab Ref mem loc P  ed3397f9e920 construction uses the P2 M Global Theory Stab Ref mem loc P  ed3397f9e920 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L24-L25

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.StabRef
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_GlobalTheory_StabRef_mem_locP__ed3397f9e920 {n : ℕ} (L : Submodule (𝓞 E) (Sp E n)) (x : Sp E n) :
    x ∈ localization₂ P.asIdeal L ↔ ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ L := by sorry

alias «GlobalTheory».«StabRef».«mem_locP'» := P2M_GlobalTheory_StabRef_mem_locP__ed3397f9e920
