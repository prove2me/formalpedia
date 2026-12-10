-- Prove2me | Theorems.hex_38.hex_5d.Thm_BlumeMayle2026_lemma13
-- name    : BlumeMayle2026.lemma13
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:30:54.0575+00:00
-- url     : https://prove2.me/theorems/385d7c83-ac6e-51fb-9dfe-0ac973b8d117
-- title:
--   Lemma 13: $bc\ge16$, $f\ge20$, $bcf\ge320$
-- statement:
--   If $b,c,d,e,f$ are even with $0<b<c<d<e<f$, $d+e=b+c+f$, $de=bc+bf+cf$, and $p,p+b,p+c,p+d,p+e,p+f$ are all prime, then $bc\ge16$, $f\ge20$ and $bcf\ge320$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Lemma 13

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem lemma13 (b c d e f p : ℕ) (hb : Even b) (hc : Even c) (hd : Even d) (he : Even e)
    (hf : Even f) (h0 : 0 < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : d + e = b + c + f) (h2 : d * e = b * c + b * f + c * f) (_hp : p.Prime)
    (hpb : (p + b).Prime) (hpc : (p + c).Prime) (hpd : (p + d).Prime) (hpe : (p + e).Prime)
    (hpf : (p + f).Prime) : 16 ≤ b * c ∧ 20 ≤ f ∧ 320 ≤ b * c * f := by sorry

end BlumeMayle2026
