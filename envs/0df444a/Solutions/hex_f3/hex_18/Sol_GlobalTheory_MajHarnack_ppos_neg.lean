-- Prove2me | solution 1 for GlobalTheory.MajHarnack.ppos_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:02:50.573548+00:00
-- url     : https://prove2.me/submissions/21fd1be5-3a77-4a8c-9ad3-2322a9952b21

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_6b.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_ppos_ppos
import Theorems.hex_ef.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_ppos_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.MajHarnack
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u : Fin r → ℂ) :
    X.ppos x τ (u - X.ppos x τ u) = 0 := by
  rw [Data.ppos_sub, X.ppos_ppos hx, sub_self]
end GlobalTheory.MajHarnack
