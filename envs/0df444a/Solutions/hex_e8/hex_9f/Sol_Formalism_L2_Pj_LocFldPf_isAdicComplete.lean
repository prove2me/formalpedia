-- Prove2me | solution 1 for Formalism.L2.Pj.LocFldPf.isAdicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:25.340249+00:00
-- url     : https://prove2.me/submissions/c2157e0b-df56-4921-9939-c532bd6b4e82

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Theorems.hex_4b.hex_43.Thm_Formalism_L2_Pj_LocFldPf_isPrecomplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open Formalism.L2.Pj.LocFldPf
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L] (w : HeightOneSpectrum R)
local notation "Lw" => adicCompletion L w
local notation "Ow" => adicCompletionIntegers L w
namespace Formalism.L2.Pj.LocFldPf
theorem _root_.solution : IsAdicComplete (IsLocalRing.maximalIdeal Ow) Ow :=
  { toIsHausdorff := inferInstance, toIsPrecomplete := isPrecomplete w }
end Formalism.L2.Pj.LocFldPf
