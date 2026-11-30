-- Prove2me | Theorems.hex_28.hex_a5.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_jMt_injective
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.jMt_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:02.17566+00:00
-- url     : https://prove2.me/theorems/28a5ae24-4c29-5c01-a919-966432e9f2ba
-- title:
--   Lattice Finiteness Free: j Mt injective
-- statement:
--   The Lattice Finiteness Free construction uses the j Mt injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L16-L34

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.jMt_injective (μ : what₂.Tup) (j : ℕ) : Function.Injective (what₂.jMt μ j) := by sorry
