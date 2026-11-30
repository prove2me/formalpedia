-- Prove2me | solution 1 for Formalism.HC.Der.hostCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T22:04:19.18664+00:00
-- url     : https://prove2.me/submissions/bf8c0907-1029-453f-bc51-ad9b56398243

import Definitions.hex_35.hex_bb.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycGrp
import Definitions.hex_69.hex_1b.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycAll
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_d0.hex_d2.Thm_Formalism_HC_D7_inertia_d
import Theorems.hex_58.hex_6e.Thm_Formalism_HC_Der_art_ch
import Theorems.hex_fc.hex_43.Thm_Formalism_HC_Der_art_surj
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_0e.hex_17.Thm_Formalism_HC_Der_conj_iff
import Theorems.hex_0e.hex_c5.Thm_Formalism_HC_Der_decomp
import Theorems.hex_2a.hex_16.Thm_Formalism_HC_Der_decompConj
import Theorems.hex_78.hex_46.Thm_Formalism_HC_Der_decomp_typeI
import Theorems.hex_f7.hex_20.Thm_Formalism_HC_Der_finrank_E
import Theorems.hex_89.hex_4c.Thm_Formalism_HC_Der_finrank_F
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_2e.hex_31.Thm_Formalism_HC_Der_frob_any
import Theorems.hex_1d.hex_5a.Thm_Formalism_HC_Der_inertia
import Theorems.hex_7d.hex_a3.Thm_Formalism_HC_Der_inertia_d
import Theorems.hex_eb.hex_3a.Thm_Formalism_HC_Der_mem_F
import Theorems.hex_67.hex_b9.Thm_Formalism_HC_Der_ps_d
import Theorems.hex_b9.hex_3a.Thm_Formalism_HC_Der_unramEF
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.Der
open Formalism.FrobeniusOrbits
variable {φ : Frame} (H : HostRaw φ)
namespace Formalism.HC.Der
theorem _root_.solution : HostCore H where
  art_surj := art_surj H
  cm := cm H
  conj_iff := conj_iff H
  finrank_E := finrank_E H
  finrank_F := finrank_F H
  mem_F := mem_F H
  art_ch := art_ch H
  ps_d := ps_d H
  frob := frob H
  frob_any := frob_any H
  inertia := inertia H
  decomp := decomp H
  inertia_d := inertia_d H
  decomp_typeI := decomp_typeI H
  decompConj := decompConj H
  unramEF := unramEF H
end Formalism.HC.Der
