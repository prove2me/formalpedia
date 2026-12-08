-- Prove2me | solution 1 for GlobalTheory.T.mem_cmCoordinateLattice_of_integral_gramPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:46.889192+00:00
-- url     : https://prove2.me/submissions/8b7ea0ad-e570-48cd-91b1-3734a136a2a5

import Mathlib
import Definitions.hex_e2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairing
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_ef.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairingStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_FlatCM_HomLat_mem_lat_of_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0) (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
    GlobalTheory.FlatCM.IsGram X gP gQ →
    ∀ barE : E →+* E, (∀ x : 𝓞 E, barE x = ((H.bar x : 𝓞 E) : E)) →
      ∀ d : Fin p → E, (∀ c ∈ GlobalTheory.FlatCM.HomLat.lat X, ∃ y : 𝓞 E, (y : E) = ∑ a, ∑ b, c a * (gP a b : E) * barE (d b)) →
        d ∈ GlobalTheory.FlatCM.HomLat.lat X := by
  first | exact @GlobalTheory.FlatCM.HomLat.mem_lat_of_dual | exact GlobalTheory.FlatCM.HomLat.mem_lat_of_dual | (intros; apply GlobalTheory.FlatCM.HomLat.mem_lat_of_dual <;> assumption)
end _root_.GlobalTheory.T
