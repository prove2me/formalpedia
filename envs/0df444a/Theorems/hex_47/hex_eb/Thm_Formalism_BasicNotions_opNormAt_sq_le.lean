-- Prove2me | Theorems.hex_47.hex_eb.Thm_Formalism_BasicNotions_opNormAt_sq_le
-- name    : Formalism.BasicNotions.opNormAt_sq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:07:40.519106+00:00
-- url     : https://prove2.me/theorems/47ebf2e8-a0ca-4f3c-8775-1e680fd0e3a3
-- title:
--   Basic Notions: op Norm At sq le
-- statement:
--   The Basic Notions construction uses the op Norm At sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1352-L1398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1352-L1398

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.opNormAt_sq_le {K : Type} [Field K] [NumberField K] [StarRing K]
    {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    {W κ : Type} [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (b' : Basis κ K W)
    (X' : InfinitePlace K → Matrix κ κ ℂ) (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (hv : v.IsComplex)
    (φ : V →ₗ[K] W) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : V, (Formalism.HermitianLatticesTheory.majAt b' X' v (φ x) (φ x)).re ≤ c * (Formalism.HermitianLatticesTheory.majAt b X v x x).re) :
    Formalism.HN.opNormAt b X b' X' v φ ^ 2 ≤ c := by sorry
