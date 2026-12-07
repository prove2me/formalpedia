-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.whole_stopped_law_restoration_congruence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:52:58.167802+00:00
-- url     : https://prove2.me/submissions/2e3ba626-b3fe-4555-9df8-a73e3944ca0c

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false


theorem solution {Ω D E F V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) (Q : Measure F)
    [SFinite P] [SFinite R] [SFinite Q]
    (p : Ω → E) (r : D → E) (decode : E × F → V)
    (hp : Measurable p) (hr : Measurable r) (hd : Measurable decode)
    (hLaw : P.map p = R.map r) :
    (P.prod Q).map (fun u => decode (p u.1,u.2)) =
    (R.prod Q).map (fun u => decode (r u.1,u.2)) := by
  change (P.prod Q).map (decode ∘ Prod.map p id) =
    (R.prod Q).map (decode ∘ Prod.map r id)
  rw [← Measure.map_map hd (hp.prodMap measurable_id),
    ← Measure.map_map hd (hr.prodMap measurable_id),
    ← Measure.map_prod_map P Q hp measurable_id,
    ← Measure.map_prod_map R Q hr measurable_id, hLaw]
