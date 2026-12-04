-- Prove2me | Theorems.hex_00.hex_80.Thm_UpperTheory_Gal_G3_HN_hodgePullS_nat_pull
-- name    : UpperTheory.Gal.G3.HN.hodgePullS_nat_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:52.407804+00:00
-- url     : https://prove2.me/theorems/0080cf3d-0f24-567d-9373-cd70734d178f
-- title:
--   HN: hodge Pull S nat pull
-- statement:
--   The HN construction uses the hodge Pull S nat pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/OmegaPullSCompRight.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/OmegaPullSCompRight.lean#L99-L107

import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3 UpperTheory.Gal.G3.HN
open PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'}

theorem UpperTheory.Gal.G3.HN.hodgePullS_nat_pull {X X' Y Y' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {g : X' ⟶ X}
    (hg : g ≫ s = s' ≫ spMap φ) {r : Y ⟶ Sp k} {r' : Y' ⟶ Sp k'} {e : Y' ⟶ Y}
    (he : e ≫ r = r' ≫ spMap φ) {f : Y ⟶ X} (hf : f ≫ s = r) {f' : Y' ⟶ X'} (hf' : f' ≫ s' = r')
    (w : e ≫ f = f' ≫ g) (a b : ℕ) (x : hodgeH s a b) :
    hodgePullS he a b (hodgePull hf a b x) = hodgePull hf' a b (hodgePullS hg a b x) := by sorry
