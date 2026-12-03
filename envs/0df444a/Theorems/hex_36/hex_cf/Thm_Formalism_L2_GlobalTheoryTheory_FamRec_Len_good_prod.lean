-- Prove2me | Theorems.hex_36.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_good_prod
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:19:21.954086+00:00
-- url     : https://prove2.me/theorems/36cf731f-b2f2-543d-b949-52418d765147
-- title:
--   Len: good prod
-- statement:
--   The Len construction uses the good prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L354-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L354-L361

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_prod (w : slopeLatticeData.FinPl K) (n : slopeLatticeData.FinPl K → ℕ) (s : Finset (slopeLatticeData.FinPl K)) :
    Good V w (∏ a ∈ s, a.1 ^ n a) (∑ a ∈ s, if a = w then n a else 0) := by sorry
