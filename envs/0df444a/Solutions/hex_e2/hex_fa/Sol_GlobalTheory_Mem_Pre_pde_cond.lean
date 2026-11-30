-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.pde_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:14.971612+00:00
-- url     : https://prove2.me/submissions/37b94c08-cf0f-4108-b87c-2dccb1264143

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
open GlobalTheory.Mem.Pre
variable (B : Pre)
namespace GlobalTheory.Mem.Pre
theorem _root_.solution : B.host.pde % (B.host.QS * B.host.q * B.host.d) = 1 ∧
    B.host.pde' % (B.host.QS * B.host.q * B.host.d) = 1 :=
  ⟨(B.level_cond _ B.host.pde_level.1).2, (B.level_cond _ B.host.pde_level.2).2⟩
end GlobalTheory.Mem.Pre
