-- Prove2me | Theorems.hex_1f.hex_d0.Thm_DRE_quadraticLower
-- name    : DRE.quadraticLower
-- status  : Proved
-- author  : @Marshall
-- created : 2026-12-11T16:29:40.880473+00:00
-- url     : https://prove2.me/theorems/1fd01f25-efa9-5792-a2d7-00769a593891
-- title:
--   A quadratic worst-case lower bound
-- statement:
--   For some positive absolute constant $B$ and every sufficiently large $n$, there is one Boolean truth table on $n$ bits such that every perfectly correct, perfectly private DRE for it has total communication at least $n^2/B$. The encoders may use unequal widths and an arbitrary finite shared seed.
-- source:
--   Justin Holmgren and Kewen Wu, Improved lower bounds for decomposable randomized encoding, Definition 1.2, Theorems 1.5 and 1.8 and §3 (common alphabet); for unequal widths restrict to a large subset of low-width senders. https://arxiv.org/html/2609.18020v1#S3

import Definitions.hex_a3.hex_52.Def_DRE_Model

namespace DRE

theorem quadraticLower :
    Lower (fun n => n ^ 2) := by sorry

end DRE
