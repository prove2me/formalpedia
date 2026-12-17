-- Prove2me | solution 2 for GlobalTheory.GoodMetric.FibreAntisymm.prod_Ioi_rev
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:32:03.330492+00:00
-- url     : https://prove2.me/submissions/22e37e21-3881-49f7-b379-719b55fb7e65

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FibreAntisymm
open GlobalTheory.GoodMetric
theorem _root_.solution {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (v (Fin.rev i) - v (Fin.rev j))) = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij' (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩) (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp
