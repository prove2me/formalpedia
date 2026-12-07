-- Prove2me | Theorems.hex_00.hex_12.Thm_CityOLDC_chr_rm
-- name    : CityOLDC.chr_rm
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.472937+00:00
-- url     : https://prove2.me/theorems/00123f4c-330a-59aa-bf4d-ed2056fba959
-- title:
--   CHR17 Thm. 1 for Reed–Muller: correct, and B queries are close to uniform
-- statement:
--   For every finite field $F$, naturals $m,d,s,D$ with $s\ge1$, $2sd\le D$, and injective nonzero nodes $\mathrm{pts}\in F^{D+1}$: the Reed–Muller LDC with curves of degree $\le2s$ is perfectly correct, and for every $B$ and every adaptive adversary $A$,
--   $$\mathrm{advCHR}(A)\le B\cdot2(D+1)^{2s-1}\big(B/|F|^m\big)^{s-1}.$$
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 §4.2, Theorem 1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **CHR17 Theorem 1 for the Reed–Muller scheme.** With `D + 1` distinct nonzero nodes,
curves of degree `≤ 2s` (`s ≥ 1`) and `D ≥ 2sd`, the Reed–Muller LDC is perfectly correct,
and `B` adaptive queries of the permuted scheme are within statistical distance
`B · 2 (D+1)^(2s-1) (B/|F|ᵐ)^(s-1)` of uniform. -/
theorem chr_rm (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d s D : ℕ) (hs : 1 ≤ s)
    (pts : Fin (D + 1) → F) (hinj : Function.Injective pts) (hnz : ∀ l, pts l ≠ 0)
    (hD : d * (2 * s) ≤ D) :
    (rmLDC F m d (2 * s) D pts).Correct ∧
      ∀ (B : ℕ) (A : OAdv (Fin m → F) (Option (Fin (D + 1) → Fin m → F)) Bool),
        advCHR (rmLDC F m d (2 * s) D pts) B A ≤
          B * (2 * ((D + 1 : ℕ) : ℝ) ^ (2 * s - 1) *
            ((B : ℝ) / (Fintype.card F : ℝ) ^ m) ^ (s - 1)) := by
  sorry

end CityOLDC
