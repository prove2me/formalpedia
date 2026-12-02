-- Prove2me | solution 1 for Besicovitch.SixPointPacking.transport_score_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:37.152707+00:00
-- url     : https://prove2.me/submissions/2059ae7e-e3ee-49a6-91b8-4e444f0ee444

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
public import Theorems.hex_10.hex_1e.Thm_Besicovitch_SixPointPacking_abs_transport_virtualDiameter_sub_le
public import Theorems.hex_65.hex_82.Thm_Besicovitch_SixPointPacking_score_pos_of_virtualDiameter_error
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {s β lower eta : ℝ} (hs : 0 < s) (hsβ : s < β) (hscore : 0 ≤ packing.score s)
    (hlower_pos : 0 < lower) (hlower : lower ≤ packing.virtualDiameter)
    (herror : s * eta < lower * (β - s))
    (hperturb : ∀ i j : packing.support,
      |dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) -
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2)| ≤ eta) :
    0 < (packing.transport hdistance).score β := by
  refine packing.score_pos_of_virtualDiameter_error (packing.transport hdistance) hs hsβ hscore
    hlower_pos hlower (packing.transport_totalRadius hdistance) ?_ herror
  exact sub_le_iff_le_add'.1
    (abs_sub_le_iff.1 (packing.abs_transport_virtualDiameter_sub_le hdistance hperturb)).1
end Besicovitch.SixPointPacking
