-- Prove2me | Theorems.hex_01.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_good_mul
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:43:42.203744+00:00
-- url     : https://prove2.me/theorems/019d615d-5859-5f73-88bc-d5580cf304a4
-- title:
--   Len: good mul
-- statement:
--   The Len construction uses the good mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L301-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L301-L308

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]

theorem Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_mul (w : slopeLatticeData.FinPl K) {J J' : Ideal (𝓞 K)} {c c' : ℕ} (h : Good V w J c) (h' : Good V w J' c') :
    Good V w (J * J') (c + c') := by sorry
