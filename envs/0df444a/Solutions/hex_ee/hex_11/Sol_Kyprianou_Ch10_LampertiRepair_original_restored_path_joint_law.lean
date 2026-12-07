-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_restored_path_joint_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:58.74977+00:00
-- url     : https://prove2.me/submissions/63b78143-a71d-42de-985d-3386092bac9f

import Theorems.hex_e5.hex_95.Thm_Kyprianou_Ch10_LampertiRepair_whole_stopped_law_restoration_congruence
import Theorems.hex_8a.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_killing_restoration_product_reorder
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution {Ω D C N A V : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace C] [MeasurableSpace N] [MeasurableSpace A] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) (E : Measure C) (Q : Measure N)
    [SFinite P] [SFinite R] [SFinite E] [SFinite Q]
    (F : Ω → A) (G : D × C → A) (decode : A × N → C × V)
    (hF : Measurable F) (hG : Measurable G) (hD : Measurable decode)
    (hLaw : P.map F = (R.prod E).map G)
    (path : D → V)
    (hRaw : (E.prod (R.prod Q)).map (fun p => decode (G (p.2.1,p.1),p.2.2)) =
      E.prod (R.map path)) :
    (P.prod Q).map (fun p => decode (F p.1,p.2)) = E.prod (R.map path) := by
  have h := Kyprianou.Ch10.LampertiRepair.whole_stopped_law_restoration_congruence P (R.prod E) Q F G decode hF hG hD hLaw
  rw [h]
  let swap (p : (D × C) × N) := (p.1.2,p.1.1,p.2)
  let m (p : C × D × N) := decode (G (p.2.1,p.1),p.2.2)
  have hm : Measurable m :=
    hD.comp ((hG.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd))
  have hs : MeasurePreserving swap ((R.prod E).prod Q) (E.prod (R.prod Q)) :=
    Kyprianou.Ch10.LampertiRepair.killing_restoration_product_reorder R E Q
  change ((R.prod E).prod Q).map (m ∘ swap) = _
  rw [← Measure.map_map hm hs.measurable,hs.map_eq]
  exact hRaw
