-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wEnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:33:16.512384+00:00
-- url     : https://prove2.me/submissions/3ecbe2f7-bf79-40df-ba51-3ee6a266715d

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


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
theorem _root_.solution : StatWEnd := by
  intro ℓ _ As AA WC OC _ _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ x M0 h0 W ϑ A hinj hal hA E hE
  obtain ⟨E', hE'⟩ := W.W4 E hE
  refine ⟨E', ?_⟩
  have hm : (Eᵀ.map (algebraMap ℤ_[ℓ] AA)).map ι = Eᵀ.map (algebraMap ℤ_[ℓ] WC) := by
    ext a b; simp [Matrix.map_apply, hal]
  have key : A * Eᵀ.map (algebraMap ℤ_[ℓ] AA) = E'.map jA * A := by
    have hminj : Function.Injective (fun M : Matrix (Fin r) (Fin r) AA => M.map ι) := by
      intro M M' h
      ext a b
      exact hinj (congrFun (congrFun h a) b)
    apply hminj
    show (A * Eᵀ.map (algebraMap ℤ_[ℓ] AA)).map ι = (E'.map jA * A).map ι
    rw [Matrix.map_mul, Matrix.map_mul, hm, hA, Matrix.smul_mul, hE', Matrix.mul_smul]
  rw [← Matrix.map_mul, key, Matrix.map_mul]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
