-- Prove2me | solution 1 for GlobalTheory.KZ.MeroRoot.nhdsNE_of_codisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:27.685749+00:00
-- url     : https://prove2.me/submissions/cddd530b-0259-4349-b8b3-ccf5bc3dd5ca

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
import Theorems.hex_10.hex_20.Thm_GlobalTheory_KZ_MeroRoot_isOpen_Hs
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_KZ_ValAt_isOpen_Hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MeroRoot
namespace GlobalTheory.KZ.MeroRoot
theorem _root_.solution {F G : ℂ → ℂ} (hFG : F =ᶠ[codiscreteWithin Hs] G) {τ : ℂ} (hτ : τ ∈ Hs) :
    F =ᶠ[𝓝[≠] τ] G := by
  have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hFG) τ hτ
  have h2 : Hs ∈ 𝓝[≠] τ := nhdsWithin_le_nhds (isOpen_Hs.mem_nhds hτ)
  filter_upwards [h1, h2] with z hz1 hz2
  rcases hz1 with hz | hz
  · exact hz
  · exact absurd hz2 hz
end GlobalTheory.KZ.MeroRoot
