-- Prove2me | solution 1 for P2M_GlobalTheory_ExpUniqCh0_map_comp__4ab759e92afa
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:20:08.710878+00:00
-- url     : https://prove2.me/submissions/ca532e5e-0110-45fd-8d17-937288d20040

import Mathlib
set_option autoImplicit false
theorem solution {S : Type} [CommRing S]
  {U V W : Type} [AddCommGroup U] [Module S U] [Module Sᵐᵒᵖ U] [IsCentralScalar S U]
  [AddCommGroup V] [Module S V] [Module Sᵐᵒᵖ V] [IsCentralScalar S V]
  [AddCommGroup W] [Module S W] [Module Sᵐᵒᵖ W] [IsCentralScalar S W]
  (f : V →ₗ[S] U) (g : W →ₗ[S] V) :
    (TrivSqZeroExt.map f).comp (TrivSqZeroExt.map g) = TrivSqZeroExt.map (f.comp g) := by
  ext <;> simp
