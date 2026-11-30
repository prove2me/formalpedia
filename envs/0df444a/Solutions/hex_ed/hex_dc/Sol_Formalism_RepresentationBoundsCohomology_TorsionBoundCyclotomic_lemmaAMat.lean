-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.lemmaAMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:50:47.185099+00:00
-- url     : https://prove2.me/submissions/63895a6d-8f49-4e8e-969d-6751d377c4a7

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
import Theorems.hex_f5.hex_80.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_over_mul
import Theorems.hex_82.hex_4b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_lemmaA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatLemmaAMat := by
  intro ℓ AA WC _ _ ι φ r hsat hcl hφ hstep Z S S' Y hS hS' hY hZ
  let T : Matrix (Fin r) (Fin r) WC →+ Matrix (Fin r) (Fin r) WC :=
    AddMonoidHom.mk' (fun M => M.map φ - S * M * S') (by
      intro a b
      rw [Matrix.map_add φ (map_add φ), Matrix.mul_add, Matrix.add_mul]
      abel)
  refine lemmaA ℓ (Matrix (Fin r) (Fin r) WC) (overGrp ι) T hsat ?_ ?_ ?_ Z ?_
  · intro x hx
    apply hcl
    intro n
    obtain ⟨a, ha, b, hab⟩ := hx n
    exact ⟨a, b, ha, hab⟩
  · intro a ha
    exact (overGrp ι).sub_mem (hφ a ha) (over_mul ι (over_mul ι hS ha) hS')
  · rintro x ⟨a, ha, b, hab⟩
    obtain ⟨A, B, hA, hAB⟩ := hstep x S S' hS hS' ⟨a, b, ha, hab⟩
    exact ⟨A, hA, B, hAB⟩
  · show OverSub ι (Z.map φ - S * Z * S')
    rw [hZ, add_sub_cancel_left]
    exact hY
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
