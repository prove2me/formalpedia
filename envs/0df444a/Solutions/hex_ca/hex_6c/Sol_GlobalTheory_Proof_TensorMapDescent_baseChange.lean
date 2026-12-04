-- Prove2me | solution 1 for GlobalTheory.Proof.TensorMapDescent.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:49.949241+00:00
-- url     : https://prove2.me/submissions/43ed8730-6f5e-47a4-8cc1-cf9adb9b3624

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_58.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OnePlaceBranchStatement
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Theorems.hex_c2.hex_20.Thm_GlobalTheory_Proof_TensorMapDescent_brOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TensorMapDescent
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory.Proof.TensorMapDescent
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.BaseChange := by
  intro K K' _ _ _ φ N n hN lam sg _ _ f _
  haveI : CharZero K' := (RingHom.charZero_iff φ.injective).mp inferInstance
  exact brOne_map φ hN lam sg f
end GlobalTheory.Proof.TensorMapDescent
