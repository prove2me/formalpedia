-- Prove2me | Theorems.hex_21.hex_8f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:42:28.02706+00:00
-- url     : https://prove2.me/theorems/218ff2c0-436d-57bc-bbdb-e9504241ada0
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec int smul  d0ec9294b898: P2 M Formalism L2 Global Theory Theory Fam Rec int smul  d0ec9294b898
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec int smul  d0ec9294b898 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec int smul  d0ec9294b898 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L580-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L580-L580

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898 (d : 𝓞 K) (v : V) : d • v = (algebraMap (𝓞 K) K d) • v := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«int_smul'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
