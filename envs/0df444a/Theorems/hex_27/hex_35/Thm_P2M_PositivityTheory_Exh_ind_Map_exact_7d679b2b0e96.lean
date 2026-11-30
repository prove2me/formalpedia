-- Prove2me | Theorems.hex_27.hex_35.Thm_P2M_PositivityTheory_Exh_ind_Map_exact_7d679b2b0e96
-- name    : P2M_PositivityTheory_Exh_ind_Map_exact_7d679b2b0e96
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:04.924135+00:00
-- url     : https://prove2.me/theorems/27353bb6-82e5-5d3e-acaa-32dba8e35c70
-- title:
--   P2 M Positivity Theory Exh ind Map exact 7d679b2b0e96: P2 M Positivity Theory Exh ind Map exact 7d679b2b0e96
-- statement:
--   The P2 M Positivity Theory Exh ind Map exact 7d679b2b0e96 construction uses the P2 M Positivity Theory Exh ind Map exact 7d679b2b0e96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/MidExact.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/MidExact.lean#L41-L51

import Mathlib
import Definitions.hex_ff.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidDefs
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_a2.hex_b2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidExact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  {ρ₁ : Representation ℂ (GL a k × GL b k) V₁} {ρ₂ : Representation ℂ (GL a k × GL b k) V₂}
  {ρ₃ : Representation ℂ (GL a k × GL b k) V₃}

theorem P2M_PositivityTheory_Exh_ind_Map_exact_7d679b2b0e96 (e : a ⊕ b ≃ n) (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Injective (ind₂Map (k := k) e f) ∧ Function.Exact (ind₂Map (k := k) e f) (ind₂Map (k := k) e g) := by sorry

alias «PositivityTheory».«Exh».«ind₂Map_exact» := P2M_PositivityTheory_Exh_ind_Map_exact_7d679b2b0e96
