-- Prove2me | solution 1 for Formalism.ExponentWindows.G.reduction_degree_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:40:33.783858+00:00
-- url     : https://prove2.me/submissions/64d4d9b4-28b5-40a8-b563-f49acbb0810c

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_18.hex_0a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_mono
import Theorems.hex_f4.hex_37.Thm_Formalism_ExponentWindows_G_reduction_degree_module
import Theorems.hex_37.hex_bc.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_dv
import Theorems.hex_fb.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fil_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : RDOf := by
  intro hR O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R G Sz g hb hG hS hη hK s hs
  obtain ⟨hF, hk, hJ⟩ := hK s hs
  obtain ⟨hA, -, -⟩ := id hF
  have hrd := reduction_degree_module hR LL (Ks s) D (R.Fil s) (R.kind s) G Sz R.η g (R.b s) hF
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hG) (by exact_mod_cast hS)
    (by exact_mod_cast hη) (fun h => by exact_mod_cast hk h) hJ
  constructor
  · intro e he
    first
      | show B.p s ^ g • e ∈ S.Nl s
      | simp only [Formalism.ExponentWindows.E.dv, Submodule.mem_comap, LinearMap.lsmul_apply]
    rw [R.mem_Nl s hs, pr_dv R hb s hs g (fun i => R.Fil s (-i)) (fil_mono hA)]
    exact hrd.1 _ ((R.mem_Nb s hs e).mp he)
  · intro e he
    first
      | show B.p s ^ g • e ∈ S.Nb s
      | simp only [Formalism.ExponentWindows.E.dv, Submodule.mem_comap, LinearMap.lsmul_apply]
    rw [R.mem_Nb s hs, pr_dv R hb s hs g
      (NbK (R.kind s) (R.b s) (UOf (R.kind s) (R.b s) R.η (R.Fil s)))
      (nbK_mono (R.kind s) (R.b s) (by positivity) _)]
    exact hrd.2 _ ((R.mem_Nl s hs e).mp he)
end Formalism.ExponentWindows.G
