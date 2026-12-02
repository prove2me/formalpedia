-- Prove2me | solution 1 for Besicovitch.SixPointPacking.scaleRadii_virtualDiameter_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:53:14.714742+00:00
-- url     : https://prove2.me/submissions/9adf772d-7401-4e12-b31a-6cdc029271cd

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (packing.scaleRadii q hq0 hq1).virtualDiameter ≤ packing.virtualDiameter := by
  unfold virtualDiameter
  apply Finset.sup'_le
  intro i hi
  apply Finset.sup'_le
  intro j hj
  have hri : q * (packing.radius i : ℝ) ≤ packing.radius i := by
    nlinarith [(packing.radius i).property.1]
  have hrj : q * (packing.radius j : ℝ) ≤ packing.radius j := by
    nlinarith [(packing.radius j).property.1]
  calc
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
          q * packing.radius i + q * packing.radius j ≤
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
          packing.radius i + packing.radius j := by gcongr
    _ ≤ packing.virtualDiameter := packing.pair_le_virtualDiameter i j
end Besicovitch.SixPointPacking
