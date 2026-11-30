-- Prove2me | Theorems.hex_02.hex_24.Thm_OAI_Problem356_FiniteCells_cellLabel_eq_some_iff
-- name    : OAI.Problem356.FiniteCells.cellLabel_eq_some_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:54:35.730515+00:00
-- url     : https://prove2.me/theorems/0224aadb-b83a-4d42-906e-62808fdc1568
-- title:
--   The label of a point in a disjoint family
-- statement:
--   Let $(A_i)$ be a pairwise disjoint family of sets, and let $\mathrm{label}(x)$ be some $i$ with $x\in A_i$ if one exists, and none otherwise. Then for every $x$ and $i$,
--   $$
--   \mathrm{label}(x)=i\iff x\in A_i .
--   $$
--
--   For disjoint cells the chosen label is the unique cell containing the point.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/PartitionLabel.lean#L20-L36

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel

open OAI OAI.Problem356 OAI.Problem356.FiniteCells
universe uX uIndex
open Set MeasureTheory

theorem OAI.Problem356.FiniteCells.cellLabel_eq_some_iff {X : Type uX} {ι : Type uIndex} {A : ι → Set X}
    (hDisjoint : Pairwise (fun i j => Disjoint (A i) (A j))) (x : X) (i : ι) :
    cellLabel A x = some i ↔ x ∈ A i := by sorry
