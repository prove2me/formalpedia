-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspHeight.volume_fd_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:16.891476+00:00
-- url     : https://prove2.me/submissions/c4ef7294-047a-49b7-9e42-83b32575ff7a

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
import Theorems.hex_9c.hex_fb.Thm_GlobalTheory_CompanionTheory_CuspHeight_volume_strip_lt_top
import Theorems.hex_6f.hex_91.Thm_GlobalTheory_CompanionTheory_CuspHeight_fd_subset_strip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight
namespace GlobalTheory.CompanionTheory.CuspHeight
theorem _root_.solution : volume (𝒟 : Set ℍ) < ⊤ :=
  (measure_mono fd_subset_strip).trans_lt volume_strip_lt_top
end GlobalTheory.CompanionTheory.CuspHeight
