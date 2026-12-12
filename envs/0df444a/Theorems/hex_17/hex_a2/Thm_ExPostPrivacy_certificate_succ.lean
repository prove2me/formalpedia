-- Prove2me | Theorems.hex_17.hex_a2.Thm_ExPostPrivacy_certificate_succ
-- name    : ExPostPrivacy.certificate_succ
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:47.555937+00:00
-- url     : https://prove2.me/theorems/17a22eda-ae52-5a31-88a1-a58030933527
-- title:
--   One-round extension of a transcript certificate
-- statement:
--   Assume the first $m$ transcript pairs have a certificate for their accumulated bill with failure $D$. If every next context admits its specified charge with failure $d$, appending the randomized request and response gives a certificate with failure $D+d$. No separate certificates are required for the first $m$ individual rounds.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 5.1, p. 8, strict excess as in Definition 4.1. Supporting result for the textbook formulation.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExPostPrivacy

theorem certificate_succ {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (m : ℕ) (D d : ℝ) (hd : 0 ≤ d)
    (hprev : Certified adj (front P A m) (bill c m) D)
    (hstep : ∀ h, Certified adj (P.rule m h).law (c.val m h) d) :
    Certified adj (front P A (m+1)) (bill c (m+1)) (D + d) := by sorry

end ExPostPrivacy
