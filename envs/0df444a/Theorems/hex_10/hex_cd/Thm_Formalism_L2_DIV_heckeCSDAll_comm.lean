-- Prove2me | Theorems.hex_10.hex_cd.Thm_Formalism_L2_DIV_heckeCSDAll_comm
-- name    : Formalism.L2.DIV.heckeCSDAll_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:49:22.652543+00:00
-- url     : https://prove2.me/theorems/10cdeb9c-0eb2-510d-b426-c63a23196ee7
-- title:
--   DIV: hecke CSDAll comm
-- statement:
--   The DIV construction uses the hecke CSDAll comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/HeckeCSDICommTrRep.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/HeckeCSDICommTrRep.lean#L51-L58

import Mathlib
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_ec.hex_01.Def_Formalism_LocalToGlobal_Columns_HeckeInertTr
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} {ST SG' : Finset (HeightOneSpectrum (𝓞 E))}
variable (S : Col.GSD K) (h : S.Ok) (c : Col.DecoPts S E n ST SG') (SG : Finset (HeightOneSpectrum (𝓞 E)))
  (S0 : Set (HeightOneSpectrum (𝓞 E)))

theorem Formalism.L2.DIV.heckeCSDAll_comm (hc : Col.HeckeCommAll c S0) :
    Col.PairComm (Sum.elim (heckeCSD S h c SG S0) (heckeCSDI S h c SG S0)) := by sorry
