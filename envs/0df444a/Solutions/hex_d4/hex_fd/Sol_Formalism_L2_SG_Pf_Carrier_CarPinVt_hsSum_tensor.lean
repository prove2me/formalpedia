-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinVt.hsSum_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:23.992822+00:00
-- url     : https://prove2.me/submissions/3ef7967b-c31e-4ffe-b652-61348e565b85

import Mathlib
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Theorems.hex_8d.hex_38.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_hsSum_indep
import Theorems.hex_50.hex_87.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_tONB_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V' : ι → Type*} [∀ i, NormedAddCommGroup (V' i)]
  [∀ i, InnerProductSpace ℂ (V' i)] [∀ i, FiniteDimensional ℂ (V' i)]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
namespace Formalism.L2.SG.Pf.Carrier.CarPinVt
theorem _root_.solution (t' : (∀ i, V' i) → H') (ht' : ∀ x y, ⟪t' x, t' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hsp : Submodule.span ℂ (Set.range t') = ⊤) (t : (∀ i, V i) → H)
    (ht : ∀ x y, ⟪t x, t y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) (A A' : H' →L[ℂ] H) (B B' : ∀ i, V' i →L[ℂ] V i)
    (hA : ∀ x, A (t' x) = t (fun i => B i (x i))) (hA' : ∀ x, A' (t' x) = t (fun i => B' i (x i))) :
    ∑ j, ⟪A (stdOrthonormalBasis ℂ H' j), A' (stdOrthonormalBasis ℂ H' j)⟫_ℂ =
      ∏ i, ∑ j, ⟪B i (stdOrthonormalBasis ℂ (V' i) j), B' i (stdOrthonormalBasis ℂ (V' i) j)⟫_ℂ := by
  rw [hsSum_indep (stdOrthonormalBasis ℂ H') (tONB t' ht' hsp) A A', Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tONB_apply, tB, hA, hA', ht]
end Formalism.L2.SG.Pf.Carrier.CarPinVt
