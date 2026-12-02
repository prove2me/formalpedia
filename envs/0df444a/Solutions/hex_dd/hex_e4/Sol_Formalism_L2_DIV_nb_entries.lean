-- Prove2me | solution 1 for Formalism.L2.DIV.nb_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:43.463687+00:00
-- url     : https://prove2.me/submissions/8aeb25ee-09de-46fb-83b7-11692a1e50cc

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_d5.Thm_Formalism_L2_DIV_lc_entries
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) (Fin n → K)) (B : GL (Fin n) K)
    (hB : IsBasisAt w M B) (d : 𝓞 K) (h1 : ∀ x ∈ M, d • x ∈ colLat (1 : GL (Fin n) K))
    (h2 : ∀ x ∈ colLat (1 : GL (Fin n) K), d • x ∈ M) :
    (∀ a b, algebraMap (𝓞 K) K d * (B : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧
    (∀ a b, algebraMap (𝓞 K) K d * ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) := by
  have h0 : IsBasisAt w (colLat (1 : GL (Fin n) K)) 1 := rfl
  constructor
  · intro a b
    have := lc_entries w hB h0 d (fun x hx => lc_le_locP w _ (h1 x hx)) a b
    rwa [inv_one, one_mul] at this
  · intro a b
    have := lc_entries w h0 hB d (fun x hx => lc_le_locP w _ (h2 x hx)) a b
    rwa [mul_one] at this
end Formalism.L2.DIV
