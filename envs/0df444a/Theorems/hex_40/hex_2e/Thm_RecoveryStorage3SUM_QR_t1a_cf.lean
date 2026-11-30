-- Prove2me | Theorems.hex_40.hex_2e.Thm_RecoveryStorage3SUM_QR_t1a_cf
-- name    : RecoveryStorage3SUM.QR.t1a_cf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:46.309126+00:00
-- url     : https://prove2.me/theorems/402e7abd-68e1-5bfe-999d-052dcf39b80b
-- title:
--   Copy-on-write interpreter on a coin-free guest without a step bound
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The abstract-image interpreter on a coin-free guest, with no bound on the number of guest steps in terms of the host width.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RS3_RR.N RS3_RR.N.A

/-- The abstract-image interpreter on a coin-free guest, with no bound on the number of guest
steps in terms of the host width. -/
theorem t1a_cf (K : RS3_RR.N.A.ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) (hcf : OCoinFree Pg) {t : ℕ} {mg mg' : ℤ → BitVec K.wg}
    (hrun : oexec K.Ng K.fg Pg K.ωc t 0 0 mg = some mg') {Zs : ZS} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wa z → K.img Zs z = ((mg z).toNat : ℤ)) (hWG : Zs.v WGV = K.wg) (c : ℕ) :
    ZRC K.E K.wh (interpA K Pg) Zs c
      (setupNCost K.wg Pg + (t * (3 * K.cT + K.cE + K.cN + 245) + 5))
      (fun Z' c' => c' = c ∧ (∀ z, InGr K.wa z → K.img Z' z = ((mg' z).toNat : ℤ)) ∧ K.J Z') := by sorry

end RecoveryStorage3SUM.QR
