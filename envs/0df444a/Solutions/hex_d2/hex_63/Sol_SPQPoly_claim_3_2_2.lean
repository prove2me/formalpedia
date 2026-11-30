-- Prove2me | solution 1 for SPQPoly.claim_3_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T07:50:35.475348+00:00
-- url     : https://prove2.me/submissions/a39620c8-a65f-44e4-a2ab-a5581ea1ca77

import Definitions.hex_02.hex_12.Def_SPQPoly_p32

open MvPolynomial SPQPoly

-- Rational square completion of the 10 × 10 Gram matrix on p. 11 of
-- Ahmadi, Dibek & Hall. The variable order is 1, a, b, a², ab, b², a³, a²b, ab², b³.
private theorem corrected_nonneg (a b : ℝ) :
    0 ≤ 17 * a ^ 6 - 20 * a ^ 4 + 7 * a ^ 2 + 18 * a + 18 * b ^ 4 - 19 * b ^ 2 -
      19 * b + 21 - 20 * a * b + b ^ 3 / 25 * (72 * b ^ 3 - 38 * b - 19 - 20 * a) := by
  let r0 : ℝ :=
    6300 + 2700 * a - 2850 * b - 1329 * a ^ 2 - 1635 * a * b - 4037 * b ^ 2 + 90 * a ^ 3
      + 1282 * a ^ 2 * b + 246 * a * b ^ 2 - 828 * b ^ 3
  let r1 : ℝ :=
    25206 * a - 1005 * b + 3357 * a ^ 2 - 9956 * a * b + 1380 * b ^ 2 - 25225 * a ^ 3
      - 1837 * a ^ 2 * b - 1221 * a * b ^ 2 - 652 * b ^ 3
  let r2 : ℝ :=
    27197019 * b + 6526008 * a ^ 2 + 12367287 * a * b - 27837545 * b ^ 2 - 8594373 * a ^ 3
      - 10675019 * a ^ 2 * b - 1176339 * a * b ^ 2 - 2552994 * b ^ 3
  let r3 : ℝ :=
    218678603613 * a ^ 2 - 97370189355 * a * b - 116302378361 * b ^ 2 + 175491582120 * a ^ 3
      - 194303169104 * a ^ 2 * b - 18335775912 * a * b ^ 2 + 106080498216 * b ^ 3
  let r4 : ℝ :=
    206856157420086 * a * b - 104961164597785 * b ^ 2 + 41742048682536 * a ^ 3
      + 102562936185644 * a ^ 2 * b - 270843916197084 * a * b ^ 2 + 68022961150017 * b ^ 3
  let r5 : ℝ :=
    2100231971165856175 * b ^ 2 + 2083870677910019766 * a ^ 3 + 294563835103102498 * a ^ 2 * b
      - 1537793750356409352 * a * b ^ 2 - 2177291110695178347 * b ^ 3
  let r6 : ℝ :=
    1124865374817651454052 * a ^ 3 + 36443147365174703881 * a ^ 2 * b
      - 956919612799062740319 * a * b ^ 2 + 140240410434288313366 * b ^ 3
  let r7 : ℝ :=
    20159202533994872750645 * a ^ 2 * b + 2342652694543930249901 * a * b ^ 2
      - 13588269386664351698594 * b ^ 3
  let r8 : ℝ :=
    6796084591513446042296398 * a * b ^ 2 - 5700539538760330626117937 * b ^ 3
  let r9 : ℝ :=
    b ^ 3
  calc
    0 ≤ r0 ^ 2 / 1890000 +
        r1 ^ 2 / 52932600 +
        r2 ^ 2 / 205658418274200 +
        r3 ^ 2 / 19824687124520765490000 +
        r4 ^ 2 / 40711514088037783606533646200 +
        r5 ^ 2 / 3519011913494073113096634590261505000 +
        r6 ^ 2 / 708743467034848724217553466743275891330000 +
        r7 ^ 2 / 523301282640625188811993092256329163173774000 +
        r8 ^ 2 / 534314218302077347409322274445315527913479139169000 +
        15704443787199085675009487 * r9 ^ 2 / 2038825377454033812688919400 := by positivity
    _ = _ := by
      dsimp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
      ring

theorem solution (x : Fin 2 → ℝ) (hx : ∀ i : Fin 2, eval x (pderiv i p32) = 0) :
    0 ≤ eval x p32 := by
  have dy := hx 1
  norm_num [p32, pderiv_C_mul, pderiv_C, pderiv_pow, pderiv_mul,
    pderiv_X, Pi.single_apply] at dy
  have h : 72 * x 1 ^ 3 - 38 * x 1 - 19 - 20 * x 0 = 0 := by
    linarith only [dy]
  have hp := corrected_nonneg (x 0) (x 1)
  rw [h, mul_zero, add_zero] at hp
  simpa only [p32, map_add, map_sub, map_mul, map_pow, eval_X, eval_C] using hp
