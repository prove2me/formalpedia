-- Prove2me | solution 1 for GlobalTheory.BalRankSym.comp_rt_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:57:52.443742+00:00
-- url     : https://prove2.me/submissions/304bce2b-de21-4259-b306-a59b9300bcee

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRankSym
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}
namespace GlobalTheory.BalRankSym
theorem _root_.solution {β : LinearMap.BilinForm ℤ X} (hβ : β ∈ GlobalTheory.BalRank.balBil H.bar X)
    (hs : ∀ y z, β y z = β z y) (y z : X) : β (H.rt • y) z = -β (H.rt • z) y := by
  rw [hβ, host_bar_rt, neg_smul, map_neg, hs]
end GlobalTheory.BalRankSym
