-- Prove2me | solution 2 for GlobalTheory.ConeSq.sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:03:49.190876+00:00
-- url     : https://prove2.me/submissions/b85dbe7f-9b27-467e-8bbc-1420438ae5e9

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMargin
import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef
import Theorems.hex_6a.hex_d4.Thm_GlobalTheory_ConeSq_zero_mem
import Theorems.hex_59.hex_83.Thm_GlobalTheory_ConeSq_add_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.ConeSq
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ConeSq
theorem _root_.solution {S : Finset (ι → ℤ)} {κ : Type} (s : Finset κ) {f : κ → Matrix ι ι ℝ}
    (h : ∀ k ∈ s, f k ∈ cone S) : ∑ k ∈ s, f k ∈ cone S :=
  Finset.sum_induction f (· ∈ cone S) (fun _ _ => add_mem) (zero_mem S) h
end GlobalTheory.ConeSq
