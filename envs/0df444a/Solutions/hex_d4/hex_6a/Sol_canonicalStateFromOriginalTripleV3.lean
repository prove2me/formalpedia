-- Prove2me | solution 1 for canonicalStateFromOriginalTripleV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:08:56.920231+00:00
-- url     : https://prove2.me/submissions/f191c4cd-8deb-4165-9dce-4bffd521794d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (w : Omega)
    (h0 : L 0 w = 0) :
    canonicalStateFromTripleV3 (OriginalLocalTimeTriple X L w) =
      (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) := by
  unfold canonicalStateFromTripleV3 OriginalLocalTimeTriple
  dsimp only
  simp only [h0, tsub_zero]
  rfl
