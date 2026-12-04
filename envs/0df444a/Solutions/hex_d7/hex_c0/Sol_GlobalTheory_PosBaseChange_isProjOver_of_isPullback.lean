-- Prove2me | solution 1 for GlobalTheory.PosBaseChange.isProjOver_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:03:13.168863+00:00
-- url     : https://prove2.me/submissions/1be86125-437e-4b76-a28d-9457be169f5e

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PosBaseChange
variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] {X X' : Scheme.{0}} {f : X ⟶ Sp k}
  {f' : X' ⟶ Sp E} {π : X' ⟶ X} (H : IsPullback π f' f (spMap (algebraMap k E)))
include H
omit [FiniteDimensional k E]
namespace GlobalTheory.PosBaseChange
theorem _root_.solution (hf : IsProjOver f) : IsProjOver f' := by
  obtain ⟨N, i, hi, e⟩ := ProjSpace.isProjOver_pullback_snd (algebraMap k E) hf
  exact ⟨N, H.isoPullback.hom ≫ i, inferInstance, by rw [Category.assoc, e, H.isoPullback_hom_snd]⟩
end GlobalTheory.PosBaseChange
