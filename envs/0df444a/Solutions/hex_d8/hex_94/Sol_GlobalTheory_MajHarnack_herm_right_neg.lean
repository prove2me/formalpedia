-- Prove2me | solution 1 for GlobalTheory.MajHarnack.herm_right_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:17.920224+00:00
-- url     : https://prove2.me/submissions/c52c5b47-12db-4d57-9ac2-0a0f736ec186

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_MajHarnack_herm_pos_neg
import Theorems.hex_72.hex_a4.Thm_GlobalTheory_MajHarnack_Hf_neg
import Theorems.hex_d8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sub_left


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
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u v : Fin r → ℂ) :
    hermC τ.1 X.Gm u (v - X.ppos x τ v) =
      - X.Hf x τ (u - X.ppos x τ u) (v - X.ppos x τ v) := by
  rw [Hf_neg X hx, hermC_sub_left, herm_pos_neg X hx]; ring
end GlobalTheory.MajHarnack
