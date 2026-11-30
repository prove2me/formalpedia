-- Prove2me | Theorems.hex_25.hex_e8.Thm_IntMul_OpenAI_R129_P_NLogN_KFY_NG_axA_le
-- name    : IntMul.OpenAI.R129.P.NLogN.KFY.NG.axA_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-20T13:27:17.490511+00:00
-- url     : https://prove2.me/theorems/25e84571-004a-4e05-ab4f-b9b61fc06c64
-- title:
--   The A axis splits as Ctr + mainA + overN (κ = 2⁻¹²⁹ constants)
-- statement:
--   **The A axis splits as Ctr + mainA + overN**, at the `same-network-129` constants.
--
--   This is `NLogN.KFY.NG.axA_le` from xuanji's $\kappa = 2^{-182}$ formalization (statement and proof unchanged apart from the constants) with the constants of §8 replaced by those of the community patch `same-network-129`: $\tau = 1 - 2^{-42}$ (same swap networks, motif exponent from $\log 10^6 < 14$), $\varepsilon = c = 2^{-43}$, $\lambda' = 1 - 2^{-85}$ ($\delta = 1/16$ unchanged). The parameter map $d = \lfloor b^{\varepsilon} \rfloor$, $K = \lfloor d^{c} \rfloor$, $\ell = \lceil L/d \rceil$, $\alpha = \lceil (12 d^2 b)^{1/4} \rceil$, $r = 2^{\ell}$ is the one of `Def_IntMul_OpenAI_R129`, and every constant-dependent name lives under `IntMul.OpenAI.R129.P`.
--
--   **Context.** The lemma belongs to the part *KFY 19: the cost of the two passes for `n` (natural-number part)*.
-- source:
--   OpenAI, Integer multiplication below n log n (preprint, 23 Sep 2026), https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Integer-multiplication-below-n-log-n-September-23-2026, §8 and §9 with the same-network-129 constants of https://github.com/CrocSwap/integer-mult-bounds. Port of `NLogN.KFY.NG.axA_le` (https://prove2.me/theorems/3c3dacf3-62a4-45e5-bd2a-d661ffcf3fb2).

import Definitions.hex_1d.hex_c2.Def_IntMul_OpenAI_R129_P_Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
open _root_.NLogN hiding PB bitE mE passP tE
open _root_.IntMul.OpenAI.R129.P.NLogN
open _root_.NLogN.KFY hiding AN ArrInv AxBnd AxBndB AxF BN BaccN BoN BqN EN JbN NF NG QN TrHyp ZN axA axB bN fsA fsB mN mainA mainB mmN overN progA progB srcsN tN trBlk trBound trC trPrc ΦN
open _root_.IntMul.OpenAI.R129.P.NLogN.KFY
open _root_.IntMul
open _root_.NLogN hiding PB bitE mE passP tE
open _root_.IntMul.OpenAI.R129.P.NLogN
open _root_.IntMul.OpenAI.Glue hiding KP dP rP αP γP ℓP
open _root_.IntMul.OpenAI.R129
open _root_.NLogN.GL hiding imE reE rndE
open _root_.NLogN.AX hiding bN
open _root_.NLogN.Rsp hiding BN KN aE cE kE pSt spSt
variable {n : ℕ} (h : NG n) {k : ℕ} (hk : k < dP n)
include h hk
set_option maxHeartbeats 4000000

open _root_.NLogN hiding PB bitE mE passP tE
open _root_.IntMul.OpenAI.R129.P.NLogN
open _root_.NLogN.KFY hiding AN ArrInv AxBnd AxBndB AxF BN BaccN BoN BqN EN JbN NF NG QN TrHyp ZN axA axB bN fsA fsB mN mainA mainB mmN overN progA progB srcsN tN trBlk trBound trC trPrc ΦN
open _root_.IntMul.OpenAI.R129.P.NLogN.KFY
open _root_.NLogN.KFY.NG hiding Lb bl casesOn d5 dbig mk nf rec recOn win2 α4
open _root_.IntMul.OpenAI.R129.P.NLogN.KFY.NG

theorem IntMul.OpenAI.R129.P.NLogN.KFY.NG.axA_le (Kc : ℝ) (Ctr : ℕ) :
    axAC Kc n k (IntMul.OpenAI.R129.P.NLogN.KFY.BN n) 20 Ctr
      (sapAxCostQ (pP n) (IntMul.OpenAI.R129.P.NLogN.KFM.srcN n k) (tN n k) (αP n) (IntMul.OpenAI.R129.P.NLogN.KFY.mN n k) (mmN n) (ΦN n) (BaccN n) (QN n)
        (BqN n)) ≤ Ctr + mainA n + overN n := by sorry
