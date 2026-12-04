-- Prove2me | Theorems.hex_2d.hex_a2.Thm_GlobalTheory_Doubling_IsKFinite_mul
-- name    : GlobalTheory.Doubling.IsKFinite.mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:55.282872+00:00
-- url     : https://prove2.me/theorems/2da275a4-d5fa-5a51-963a-99d227c6b5f5
-- title:
--   Is KFinite: mul
-- statement:
--   The Is KFinite construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L17-L21

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitFinCutIdeleOfNotMem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_cb.hex_63.Thm_GlobalTheory_LocalGlobalChar_ev_ind
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_LocalGlobalChar_tendsto_eps_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Filter Topology
open GlobalTheory.LocalGlobalChar (eps ev_ind tendsto_eps_tens)
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.Doubling.IsKFinite.mul {Φ Ψ : G → ℂ} (h : IsKFinite K Φ) (h' : IsKFinite K Ψ) : IsKFinite K fun g => Φ g * Ψ g := by sorry
