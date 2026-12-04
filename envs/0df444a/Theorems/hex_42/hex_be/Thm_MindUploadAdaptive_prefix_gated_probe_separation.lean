-- Prove2me | Theorems.hex_42.hex_be.Thm_MindUploadAdaptive_prefix_gated_probe_separation
-- name    : MindUploadAdaptive.prefix_gated_probe_separation
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T00:38:58.449356+00:00
-- url     : https://prove2.me/theorems/42be151f-1251-5b65-a31e-4433cbfa7ae4
-- title:
--   Exact adaptive versus fixed probe requirements in a prefix-gated identification benchmark
-- statement:
--   A toy identification benchmark has one hidden binary word of length $d$. A permissible probe indexed by a binary prefix $q$ returns 1 exactly when the word starts with $q1$; it returns 0 otherwise. In particular, a probe outside the hidden branch is indistinguishable from a negative response on that branch.
--
--   Prove two claims. First, an adaptive experiment recovers the word in $d$ probes by querying the prefix already recovered, appending the returned bit each time. Second, a fixed set of probes distinguishes every pair of length-$d$ words if and only if it contains every prefix of length strictly less than $d$. Thus the minimum number of distinct fixed probes is $2^d-1$, counting all such prefixes. The Lean theorem states the exact set criterion and the correctness of the adaptive reconstruction, not a separate cardinality lemma.
--
--   This is a deterministic, noiseless benchmark for the value of choosing model-discriminating interventions after earlier outcomes. It does not claim this adaptive advantage for arbitrary stimuli, experimental budgets, or biological systems.
-- source:
--   mind-upload.com Research guide, Six experiments built from the literature, item 3 (R05–R06): select interventions at which candidate rules make different predictions, https://mind-upload.com/action.html . The prefix-gated query model is an explicitly synthetic example, not a claim about empirical learning rules.

import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

namespace MindUploadAdaptive

def probe : List Bool → List Bool → Bool
  | [], _ => false
  | b :: _, [] => b
  | b :: xs, a :: q => if b = a then probe xs q else false

def decode : ℕ → (List Bool → Bool) → List Bool
  | 0, _ => []
  | d+1, obs =>
    let b := obs []
    b :: decode d (fun q => obs (b :: q))
end MindUploadAdaptive

namespace MindUploadAdaptive
theorem prefix_gated_probe_separation (d : ℕ) :
    (∀ xs : List Bool, xs.length = d → decode d (probe xs) = xs) ∧
    (∀ S : Set (List Bool),
      (∀ xs ys : List Bool, xs.length = d → ys.length = d →
        (∀ q ∈ S, probe xs q = probe ys q) → xs = ys) ↔
      (∀ p : List Bool, p.length < d → p ∈ S)) := by sorry
end MindUploadAdaptive
