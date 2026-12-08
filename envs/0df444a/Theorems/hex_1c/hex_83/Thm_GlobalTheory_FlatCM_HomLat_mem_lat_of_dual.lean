-- Prove2me | Theorems.hex_1c.hex_83.Thm_GlobalTheory_FlatCM_HomLat_mem_lat_of_dual
-- name    : GlobalTheory.FlatCM.HomLat.mem_lat_of_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:57:33.39148+00:00
-- url     : https://prove2.me/theorems/1c83ad80-709c-5dfa-b847-564534884c57
-- title:
--   Hom Lat: mem lat of dual
-- statement:
--   The Hom Lat construction uses the mem lat of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCmCoordinateLatticeOfIntegralGramPairing.lean#L15-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCmCoordinateLatticeOfIntegralGramPairing.lean#L15-L60

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_63.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearHomPowEqOfKillsComplexTorsionStatement
import Definitions.hex_96.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearHomKillsTorsionOfWeilPairingDivisibleStatement
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLinearHomSpanGramFormStatement
import Definitions.hex_e2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairing
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat

theorem GlobalTheory.FlatCM.HomLat.mem_lat_of_dual : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0) (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
    GlobalTheory.FlatCM.IsGram X gP gQ →
    ∀ barE : E →+* E, (∀ x : 𝓞 E, barE x = ((H.bar x : 𝓞 E) : E)) →
      ∀ d : Fin p → E, (∀ c ∈ GlobalTheory.FlatCM.HomLat.lat X, ∃ y : 𝓞 E, (y : E) = ∑ a, ∑ b, c a * (gP a b : E) * barE (d b)) →
        d ∈ GlobalTheory.FlatCM.HomLat.lat X := by sorry
