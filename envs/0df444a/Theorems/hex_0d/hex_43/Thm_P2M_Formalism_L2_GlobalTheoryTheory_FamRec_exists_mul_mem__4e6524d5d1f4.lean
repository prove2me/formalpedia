-- Prove2me | Theorems.hex_0d.hex_43.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:43.245206+00:00
-- url     : https://prove2.me/theorems/0d43d3a0-73f6-56d8-b3c8-cc390ec3589b
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec exists mul mem  4e6524d5d1f4: P2 M Formalism L2 Global Theory Theory Fam Rec exists mul mem  4e6524d5d1f4
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec exists mul mem  4e6524d5d1f4 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec exists mul mem  4e6524d5d1f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L586-L609
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L586-L609

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4 (L : Submodule (𝓞 K) V) (v : V) (hv : v ∈ Submodule.span K (L : Set V)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • v ∈ L := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«exists_mul_mem'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4
