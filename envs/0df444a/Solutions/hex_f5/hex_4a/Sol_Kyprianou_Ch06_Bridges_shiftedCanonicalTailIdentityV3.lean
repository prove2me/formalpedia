-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedCanonicalTailIdentityV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T19:38:46.478563+00:00
-- url     : https://prove2.me/submissions/110f43fe-9efd-40b5-b6d8-c094a3028d1f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_b0.hex_19.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailLifetimeV4
import Theorems.hex_8a.hex_3e.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailTerminalV4
import Theorems.hex_10.hex_e2.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailConfigurationV5
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P,
      Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w) =
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal),
        terminalExcursionV2 X L w,
        ((preterminalExcursionConfigurationV2 X L w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) := by
  filter_upwards
    [shiftedCanonicalTailLifetimeV4 P X F L hX hLocal hRegular hMesh s,
      shiftedCanonicalTailTerminalV4 P X F L hX hLocal hRegular hMesh s,
      shiftedCanonicalTailConfigurationV5 P X F L hX hLocal hRegular hMesh s]
    with w hLife hTerminal hConfiguration hFinite
  exact Prod.ext (hLife hFinite)
    (Prod.ext (hTerminal hFinite) (hConfiguration hFinite))
