-- Prove2me | Theorems.hex_3a.hex_5f.Thm_P2M_PositivityTheory_RgBcC_VC_KN_nil_mem__b8f5d822159f
-- name    : P2M_PositivityTheory_RgBcC_VC_KN_nil_mem__b8f5d822159f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:59.437299+00:00
-- url     : https://prove2.me/theorems/3a5fba74-3f82-5b52-ac70-89a202c533ea
-- title:
--   P2 M Positivity Theory Rg Bc C VC KN nil mem  b8f5d822159f: P2 M Positivity Theory Rg Bc C VC KN nil mem  b8f5d822159f
-- statement:
--   The P2 M Positivity Theory Rg Bc C VC KN nil mem  b8f5d822159f construction uses the P2 M Positivity Theory Rg Bc C VC KN nil mem  b8f5d822159f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/KerNIdB.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/KerNIdB.lean#L23-L27

import Definitions.hex_37.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdA
import Definitions.hex_30.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.KN
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_VC_KN_nil_mem__b8f5d822159f {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂) {u : G n} (hu : u ∈ nilSet W₁ W₂) :
    ∀ v ∈ W₂, u.val *ᵥ v ∈ W₂ := by sorry

alias «PositivityTheory».«RgBcC».«VC».«KN».«nil_mem₂» := P2M_PositivityTheory_RgBcC_VC_KN_nil_mem__b8f5d822159f
