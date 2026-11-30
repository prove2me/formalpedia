-- Prove2me | Theorems.hex_03.hex_04.Thm_OAI_Problem356_finite_eventual_neighborhoods
-- name    : OAI.Problem356.finite_eventual_neighborhoods
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:59:55.310474+00:00
-- url     : https://prove2.me/theorems/0304db9e-8423-4c7d-89cd-53aa79417874
-- title:
--   A common radius for finitely many local properties
-- statement:
--   Let $s$ be a finite index set, $p_i$ points of a pseudometric space and $P_i$ properties with $P_i(x)$ for all $x$ near $p_i$ ($i\in s$). Then there is $r>0$ such that
--   $$
--   d(x,p_i)<r\implies P_i(x)\qquad\text{for all }i\in s .
--   $$
--
--   A single radius serves all finitely many centers. This lets the five components be chosen as balls of one size.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/CertificateNeighborhoods.lean#L14-L36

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
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate

open OAI OAI.Problem356
universe uIndex uX uY
open Set Filter Metric
open scoped ENNReal

theorem OAI.Problem356.finite_eventual_neighborhoods {ι : Type uIndex} {X : Type uX} [PseudoMetricSpace X]
    (s : Finset ι) (p : ι → X) (P : ι → X → Prop)
    (hP : ∀ i ∈ s, ∀ᶠ x in nhds (p i), P i x) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, ∀ x, dist x (p i) < r → P i x := by sorry
