-- Prove2me | Theorems.hex_3a.hex_56.Thm_V7_Stage8Main_currentMethod_anchor_splice
-- name    : V7.Stage8Main.currentMethod_anchor_splice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:26:07.363807+00:00
-- url     : https://prove2.me/theorems/3a56e1a8-0c94-570f-864b-de8f75a0dfc0
-- title:
--   Stage8 Main: current Method anchor splice
-- statement:
--   The Stage8 Main construction uses the current Method anchor splice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/AnchorSplice.lean#L32-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/AnchorSplice.lean#L32-L88

import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
import Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
import Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.currentMethod_anchor_splice (oracle : PairOracle d)
    (input : MethodInput d) (hp : 1 < input.p) (heps : 0 < input.eps)
    (hM0 : 0 < input.M0) (cached : CachedPair d)
    (hcached : cached.observation = oracle.observe input.x0)
    (G : ℝ) (hGdef : G = lpNorm (conjugateExponent input.p)
      cached.observation.gradient) (hG : 0 < G) :
    ∀ {anchorFuel epoch : ℕ} {anchorHistory : List (Observation d)}
      {anchorResult : O3.AnchorResult d} {publicPrefix : List (Observation d)}
      {tailFuel : ℕ} {result : O3.RunResult d},
      O3.runAnchor oracle
          (O3.anchorPrefixConfig input.toO3 cached.observation.value
            cached.observation.gradient G)
          anchorFuel epoch anchorHistory = some anchorResult →
      (currentMethod d).runFuel oracle tailFuel
          (.controllerReady
            (runtimeDataFromAnchor input hp heps hM0 cached G hGdef hG anchorResult)
            initialRuntimeControllerState)
          (publicPrefix ++ anchorResult.observations) = some result →
      ∃ methodFuel,
        (currentMethod d).runFuel oracle methodFuel
            (.anchoring input hp heps hM0 cached G hGdef hG epoch anchorHistory)
            (publicPrefix ++ anchorHistory) = some result := by sorry
