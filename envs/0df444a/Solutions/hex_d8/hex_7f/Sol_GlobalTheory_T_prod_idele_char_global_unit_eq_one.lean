-- Prove2me | solution 1 for GlobalTheory.T.prod_idele_char_global_unit_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:19.287189+00:00
-- url     : https://prove2.me/submissions/4a821286-84ca-49bc-a942-8ac041e00b75

import Mathlib
import Definitions.hex_11.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdIdeleCharGlobalUnitEqOne
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_c8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdIdeleCharGlobalUnitEqOneStatement
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_ProdLocUnit_prod_locUnit_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (B : Type) [CommGroup B] (ψ : Ideles F →* B), IsOpen (ψ.ker : Set (Ideles F)) → (∀ k : Fˣ, ψ (diagUnits F k) = 1) → ∀ (a : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∉ T, ψ (locUnit F v a) = 1) → ∏ v ∈ T, ψ (locUnit F v a) = 1 := by
  first | exact @GlobalTheory.ProdLocUnit.prod_locUnit_eq_one | exact GlobalTheory.ProdLocUnit.prod_locUnit_eq_one | (intros; apply GlobalTheory.ProdLocUnit.prod_locUnit_eq_one <;> assumption)
end _root_.GlobalTheory.T
