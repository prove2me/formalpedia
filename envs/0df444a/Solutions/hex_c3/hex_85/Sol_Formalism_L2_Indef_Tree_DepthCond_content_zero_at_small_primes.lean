-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthCond.content_zero_at_small_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:23.735131+00:00
-- url     : https://prove2.me/submissions/55394ce5-fdea-483e-aa3f-fd4a742ce4f0

import Mathlib
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ContentZeroAtSmallPrimes
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_Indef_Tree_DepthCond_content_prime_condition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
namespace Formalism.L2.Indef.Tree.DepthCond
theorem _root_.solution (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ)
    (hPg : LeafPage O) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd) :
    ∀ w : HeightOneSpectrum (𝓞 K), plc w ∈ O.sm → ∀ j, N.F0 w j = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg1t, hg2t, -, -, -⟩ := hPg
  obtain ⟨hg1, hg2, -, -, hsm⟩ := tP
  intro w h2 j
  rw [tF w j]
  show Nd.FjP (ι j) (plc w) = 0
  apply (content_prime_condition_holds Nd (ι j) (plc w)).2.1
  · rw [← hg1]; exact fun h => hg1t (h ▸ h2)
  · rw [← hg2]; exact fun h => hg2t (h ▸ h2)
  · exact Or.inl (hsm ▸ h2)
end Formalism.L2.Indef.Tree.DepthCond
