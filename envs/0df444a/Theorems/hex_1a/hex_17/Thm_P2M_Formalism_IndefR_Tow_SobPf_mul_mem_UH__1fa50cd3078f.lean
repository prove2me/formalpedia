-- Prove2me | Theorems.hex_1a.hex_17.Thm_P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f
-- name    : P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:13:33.51647+00:00
-- url     : https://prove2.me/theorems/1a175044-9217-475a-a2f6-c73a52713c67
-- title:
--   P2 M Formalism Indef R Tow Sob Pf mul mem UH  1fa50cd3078f: P2 M Formalism Indef R Tow Sob Pf mul mem UH  1fa50cd3078f
-- statement:
--   The P2 M Formalism Indef R Tow Sob Pf mul mem UH  1fa50cd3078f construction uses the P2 M Formalism Indef R Tow Sob Pf mul mem UH  1fa50cd3078f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfA.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfA.lean#L31-L39

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f (G : Matrix (Fin n) (Fin n) ℂ) :
    ∀ a ∈ Formalism.QuantumDeterminants.UH G, ∀ b ∈ Formalism.QuantumDeterminants.UH G, a * b ∈ Formalism.QuantumDeterminants.UH G := by sorry

alias «Formalism».«IndefR».«Tow».«SobPf».«mul_mem_UH₂» := P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f
