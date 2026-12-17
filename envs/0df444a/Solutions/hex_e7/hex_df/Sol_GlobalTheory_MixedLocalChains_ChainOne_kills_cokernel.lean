-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.ChainOne.kills_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:45.856218+00:00
-- url     : https://prove2.me/submissions/20866810-5a63-432a-811a-1ac7efd82580

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.MixedLocalChains.ChainOne
theorem _root_.solution {a b : Γ((Model.base O).X, ⊤)} (h : a ∣ b) :
    Kills b (cokernel (smulHom (sO O) a)) := by
  obtain ⟨c, rfl⟩ := h
  unfold Kills
  rw [← cancel_epi (cokernel.π (smulHom (sO O) a)), comp_zero, ← smulHom_comp, smulHom_mul,
    Category.assoc, cokernel.condition, comp_zero]
end GlobalTheory.MixedLocalChains.ChainOne
