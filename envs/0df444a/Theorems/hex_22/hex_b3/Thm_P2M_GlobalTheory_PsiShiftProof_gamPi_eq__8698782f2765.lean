-- Prove2me | Theorems.hex_22.hex_b3.Thm_P2M_GlobalTheory_PsiShiftProof_gamPi_eq__8698782f2765
-- name    : P2M_GlobalTheory_PsiShiftProof_gamPi_eq__8698782f2765
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:48.428802+00:00
-- url     : https://prove2.me/theorems/22b3ab26-d358-5632-8dd8-879cae75c033
-- title:
--   P2 M Global Theory Psi Shift Proof gam Pi eq  8698782f2765: P2 M Global Theory Psi Shift Proof gam Pi eq  8698782f2765
-- statement:
--   The P2 M Global Theory Psi Shift Proof gam Pi eq  8698782f2765 construction uses the P2 M Global Theory Psi Shift Proof gam Pi eq  8698782f2765 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfAssembleMem.lean#L359-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfAssembleMem.lean#L359-L360

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem P2M_GlobalTheory_PsiShiftProof_gamPi_eq__8698782f2765 (x : k⸨X⸩) : FrobeniusBinomialReduction.gamπ k l x = gamPi k l x := by sorry

alias «GlobalTheory».«PsiShiftProof».«gamPi_eq'» := P2M_GlobalTheory_PsiShiftProof_gamPi_eq__8698782f2765
