-- Prove2me | Theorems.hex_19.hex_80.Thm_IntMul_OpenAI_R154_P_NLogN_KFY_shPad_bsN
-- name    : IntMul.OpenAI.R154.P.NLogN.KFY.shPad_bsN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-20T03:22:08.975607+00:00
-- url     : https://prove2.me/theorems/19807075-3daa-42da-9b36-3497ce25b8d6
-- title:
--   shPad_bsN (KFY 10: `tensorGo` as an iteration over rotated shapes) (κ = 2⁻¹⁵⁴ constants)
-- statement:
--   **shPad_bsN (KFY 10: `tensorGo` as an iteration over rotated shapes)**, at the `frozen-154` constants.
--
--   This is `NLogN.KFY.shPad_bsN` from xuanji's $\kappa = 2^{-182}$ formalization (statement and proof unchanged) with the constants of §8 replaced by those of the community patch `frozen-154`: $\varepsilon = c = 2^{-51}$, $\lambda' = 1 - 2^{-102}$ ($\tau = 1 - 2^{-50}$ and $\delta = 1/16$ unchanged). The parameter map $d = \lfloor b^{\varepsilon} \rfloor$, $K = \lfloor d^{c} \rfloor$, $\ell = \lceil L/d \rceil$, $\alpha = \lceil (12 d^2 b)^{1/4} \rceil$, $r = 2^{\ell}$ is the one of `Def_IntMul_OpenAI_R154`, and every constant-dependent name lives under `IntMul.OpenAI.R154.P`.
--
--   **Context.** The lemma belongs to the part *KFY 10: `tensorGo` as an iteration over rotated shapes*: `stepL R f L`: transpose the head axis of the shape `R` to the end (`transposeL`), apply `f` to
--   the consecutive lines. `iterL dims fs k` applies the steps for the rotations `dims.rotate j`,
--   `j < k`. **`tensorGo_iterL`**: `tensorGo` of the list `(dims_i, fs i)_i` is `iterL dims fs d`.
-- source:
--   OpenAI, Integer multiplication below n log n (preprint, 23 Sep 2026), https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Integer-multiplication-below-n-log-n-September-23-2026, §8 and §9 with the frozen-154 constants of https://github.com/CrocSwap/integer-mult-bounds. Port of `NLogN.KFY.shPad_bsN` (https://prove2.me/theorems/66f67c47-0ef8-402b-9adf-d31149c39f9b).

import Definitions.hex_e1.hex_a0.Def_IntMul_OpenAI_R154_P_Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open _root_.NLogN hiding PB bitE mE passP tE
open _root_.IntMul.OpenAI.R154.P.NLogN
open _root_.NLogN.KFY hiding AN ArrInv AxBnd AxBndB AxF BN BaccN BoN BqN EN JbN NF NG QN ZN bN fsA fsB mN mainA mainB mmN overN srcsN tN ΦN
open _root_.IntMul.OpenAI.R154.P.NLogN.KFY
open _root_.IntMul
open _root_.IntMul.HvdH
open _root_.IntMul.HvdH.Ref hiding bflyB bflyT dcomX dcomY difZ ditZ pmulZ
open _root_.NLogN.KFM hiding BaseOK BigCtx ChainSizes Close D18Regs DE DescRegs ErC EsN LRegs LineNeed NcN P18IL QRegs TrRegs bLn baseSt bigP bitE bsN cLineU chirpGN dS descChirpN descLineN descPhiN dpN fmB gapR kBigF kChirp kDig kFin kFinA kFt kFtF kGm kIn kInF kLine kMul kPhi kRd kShF kShl kSm liftL lineG mN muN parC parQV prodN pushL sB sBD sCmp setC setP setupA setupS setupSt srcN stD tB tBD tF tsN ubar wFR wU zsWf
open _root_.IntMul.OpenAI.R154.P.NLogN.KFM
open _root_.IntMul.OpenAI.Glue hiding KP dP rP αP γP ℓP
open _root_.IntMul.OpenAI.R154
open _root_.IntMul.OpenAI.RP
open _root_.NLogN.KFB (GI gflat)

open _root_.NLogN hiding PB bitE mE passP tE
open _root_.IntMul.OpenAI.R154.P.NLogN
open _root_.NLogN.KFY hiding AN ArrInv AxBnd AxBndB AxF BN BaccN BoN BqN EN JbN NF NG QN ZN bN fsA fsB mN mainA mainB mmN overN srcsN tN ΦN
open _root_.IntMul.OpenAI.R154.P.NLogN.KFY

theorem IntMul.OpenAI.R154.P.NLogN.KFY.shPad_bsN {n : ℕ} (hn : IntMul.OpenAI.Glue.n0 ≤ n) (k : ℕ) :
    shPad (ℓP n - 1) (IntMul.OpenAI.R154.P.NLogN.KFM.bsN n k) = (List.ofFn (IntMul.OpenAI.R154.P.NLogN.KFM.tB n)).rotate k := by sorry
