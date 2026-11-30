-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.ev_ne_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:13:16.112617+00:00
-- url     : https://prove2.me/submissions/42cba849-f57f-4f50-adcc-20742a69df76

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_b0.hex_bc.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_map_ev
import Theorems.hex_1c.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_aeval_blockScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {f : MRing ι} {d : K → ℕ} (hd : IsMultiHomog f d)
    (hf : f ∉ mCoordIdeal y) (t : K → Ω) (ht : ∀ k, t k ≠ 0) : aeval (fun p => y p / t p.1) f ≠ 0 := by
  have h1 := aeval_blockScale hd (fun k => (t k)⁻¹) y
  have h2 := aeval_blockScale hd (fun k => (X k : MvPolynomial K Ω)) fun p => C (y p)
  simp only [div_eq_inv_mul]
  rw [h1]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (inv_ne_zero (ht k))) fun h => hf ?_
  refine Eq.trans ?_ (h2.trans (mul_eq_zero_of_right _
    ((map_ev (C : Ω →+* MvPolynomial K Ω) y f).symm.trans (by rw [h, map_zero]))))
  refine (map_ev (RingHom.id (MvPolynomial K Ω)) _ f).trans ?_
  simp only [RingHom.id_apply, mul_comm (C (y _))]
  first | rfl | (congr 2; exact Subsingleton.elim _ _)
end PositivityTheory.UnitarySelfGeneration.AlgOv
