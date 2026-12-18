-- Prove2me | solution 1 for GlobalTheory.LowFilt.Transv.sup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:24:18.30697+00:00
-- url     : https://prove2.me/submissions/56fccb71-7448-4570-95d3-3d8a10c054da

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_d3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCastStatement
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneModMaximalMemOtherMaximalsOverNatStatement
import Definitions.hex_51.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupSmulTopEqTopOfForallMaximalOverNatStatement
import Definitions.hex_6f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorMapsIntoIdealOfNotOntoModStatement
import Definitions.hex_62.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantTraceGeneratorLocalStatement
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFormFactorThroughTraceGeneratorStatement
import Definitions.hex_7e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicImageNotOntoModConjIdealStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeSubmoduleImprovedModPrimeOfOrthogoStatement
import Definitions.hex_f9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankOneChangeImprovesImageRealPrimeStatement
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeSubmoduleImprovedModPrimeOfNeConjStatement
import Definitions.hex_84.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeTransversalIsotropic
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_64.hex_f6.Thm_GlobalTheory_T_sup_smul_top_eq_top_of_forall_maximal_over_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.Transv
namespace GlobalTheory.LowFilt.Transv
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
    (N : Submodule (𝓞 E) X) (n : ℕ) (hn : 0 < n)
    (h : ∀ 𝔮 : Ideal (𝓞 E), 𝔮.IsMaximal → (n : 𝓞 E) ∈ 𝔮 → N ⊔ 𝔮 • (⊤ : Submodule (𝓞 E) X) = ⊤),
    N ⊔ Ideal.span {(n : 𝓞 E)} • (⊤ : Submodule (𝓞 E) X) = ⊤ :=
  GlobalTheory.T.sup_smul_top_eq_top_of_forall_maximal_over_nat
end GlobalTheory.LowFilt.Transv
