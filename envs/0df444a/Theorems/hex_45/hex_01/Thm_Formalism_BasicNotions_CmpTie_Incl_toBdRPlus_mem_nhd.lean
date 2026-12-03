-- Prove2me | Theorems.hex_45.hex_01.Thm_Formalism_BasicNotions_CmpTie_Incl_toBdRPlus_mem_nhd
-- name    : Formalism.BasicNotions.CmpTie.Incl.toBdRPlus_mem_nhd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:13.988438+00:00
-- url     : https://prove2.me/theorems/4501a234-f983-5a98-aca6-cea8975922be
-- title:
--   Incl: to Bd RPlus mem nhd
-- statement:
--   The Incl construction uses the to Bd RPlus mem nhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ContinuousToBdRPlus.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ContinuousToBdRPlus.lean#L14-L22

import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ContinuousToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF Ideal
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]

theorem Formalism.BasicNotions.CmpTie.Incl.toBdRPlus_mem_nhd (n k : ℕ) (y : Acris p R) :
    Acris.toBdRPlus p R ((p : Acris p R) ^ (n + k) * y) ∈ BdRPlus.nhd p R (n, k) := by sorry
