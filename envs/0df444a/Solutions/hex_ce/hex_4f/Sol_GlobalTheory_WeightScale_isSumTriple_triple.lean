-- Prove2me | solution 1 for GlobalTheory.WeightScale.isSumTriple_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:35.041864+00:00
-- url     : https://prove2.me/submissions/e8f5bf46-dbb8-4c71-ac01-90973de4338a

import Mathlib
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Theorems.hex_af.hex_41.Thm_GlobalTheory_WeightScale_addXYZ_triple
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_WeightScale_diagXYZ_triple
import Theorems.hex_1e.hex_53.Thm_GlobalTheory_WeightScale_proportional_triple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
open GlobalTheory GlobalTheory.WeightScale
variable {A B : Type*} [CommRing A] [CommRing B]
namespace GlobalTheory.WeightScale
theorem _root_.solution {u : A} {V : WeierstrassCurve A} (hV : curve u V = V)
    {P Q T : Fin 3 → A} (h : IsSumTriple V P Q T) :
    IsSumTriple V (triple u P) (triple u Q) (triple u T) := by
  have h₁ := addXYZ_triple u V P Q
  have h₂ := diagXYZ_triple u V P Q
  rw [hV] at h₁ h₂
  exact ⟨h₁ ▸ proportional_triple u _ h.add, h₂ ▸ proportional_triple u _ h.diag⟩
end GlobalTheory.WeightScale
