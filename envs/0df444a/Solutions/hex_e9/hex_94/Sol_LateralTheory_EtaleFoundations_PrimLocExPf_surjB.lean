-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimLocExPf.surjB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:24.596294+00:00
-- url     : https://prove2.me/submissions/96878051-60d2-4074-bd5f-b3be9f039e5a

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocExPf
namespace LateralTheory.EtaleFoundations.PrimLocExPf
theorem _root_.solution (A : Type) [CommRing A] (q : ℕ) [NeZero q] :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (AdjoinRoot (cyc A q)))) := by
  intro p
  haveI : Nontrivial A := ⟨⟨0, 1, fun h => p.2.ne_top (by rw [Ideal.eq_top_iff_one, ← h]; exact p.1.zero_mem)⟩⟩
  have hm := cyc_monic A q
  have hdeg : 0 < (cyc A q).natDegree := by
    show 0 < ((cyclotomic q ℤ).map (Int.castRingHom A)).natDegree
    rw [(cyclotomic.monic q ℤ).natDegree_map, natDegree_cyclotomic]; exact Nat.totient_pos.mpr (Nat.pos_of_neZero q)
  haveI : Module.Free A (AdjoinRoot (cyc A q)) := .of_basis (AdjoinRoot.powerBasis' hm).basis
  haveI : Nontrivial (AdjoinRoot (cyc A q)) := by
    have hne : (AdjoinRoot.powerBasis' hm).basis ⟨0, hdeg⟩ ≠ 0 := (AdjoinRoot.powerBasis' hm).basis.ne_zero _
    exact nontrivial_of_ne _ _ hne
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat p
end LateralTheory.EtaleFoundations.PrimLocExPf
