-- Prove2me | Theorems.hex_3b.hex_dc.Thm_DiscreteGroups_sglob_LConvGenR_step
-- name    : DiscreteGroups.sglob.LConvGenR.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:07.326267+00:00
-- url     : https://prove2.me/theorems/3bdca5f7-e230-5d7b-94c3-848db5e8d732
-- title:
--   LConv Gen R: step
-- statement:
--   The LConv Gen R construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvGen.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvGen.lean#L21-L44

import Definitions.hex_73.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsColChar
import Definitions.hex_d2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipRadStdBlocksTwoNeBotStatement
import Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM DiscreteGroups.sglob.LConvGenF
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)

theorem DiscreteGroups.sglob.LConvGenR.step {c : kˣ} (hc : HasConductor ψ c) (hcusp : IsCuspidal π) (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j)
    (h0 : KN π ψ (j + 1) ≠ ⊤) : KN π ψ j ≠ ⊤ := by sorry
