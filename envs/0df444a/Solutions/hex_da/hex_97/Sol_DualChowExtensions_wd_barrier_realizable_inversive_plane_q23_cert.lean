-- Prove2me | solution 1 for DualChowExtensions.wd_barrier_realizable_inversive_plane_q23_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:16:40.800263+00:00
-- url     : https://prove2.me/submissions/6b547652-17d9-4eaf-9000-733fa1a701fd

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution :
    let c530_3 : Int := (530 * 529 * 528) / 6
    let c24_3  : Int := (24 * 23 * 22) / 6
    let W0 : Int := 3378056
    let W1 : Int := 740168
    let D0 : Int := 4326047
    let D1 : Int := 948519
    let c0 : Int := 3378056
    let c1 : Int := 5346584
    let A0 : Int := 3238400
    let A1 : Int := 19427606
    let A2 : Int := 5274566
    c530_3 = 12190 * c24_3
    ∧ W1 * D0 - W0 * D1 = -2148743168
    ∧ W1 * D0 < W0 * D1
    ∧ A0 * (c1 * c1) - A1 * (c0 * c1) + A2 * (c0 * c0) < 0 := by
  intro c530_3 c24_3 W0 W1 D0 D1 c0 c1 A0 A1 A2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [c530_3, c24_3, W0, W1, D0, D1, c0, c1, A0, A1, A2]
