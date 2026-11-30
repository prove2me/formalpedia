-- Prove2me | solution 1 for GlobalTheory.ExportCompare.thetaMt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:34:09.820603+00:00
-- url     : https://prove2.me/submissions/9759a00c-da72-4b2d-8220-178364e24598

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_91.hex_bb.Thm_GlobalTheory_ExportCompare_span_incl_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O']
variable (k : ℕ) [Algebra (X.Ok i k) O'] [IsScalarTower (X.O i) (X.Ok i k) O']
namespace GlobalTheory.ExportCompare
theorem _root_.solution (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ) :
    (ToricLatticeDenominators.ThetaMt Y i j b O' k Q ψ).map (ToricLatticeDenominators.eExt Y i j b O') =
      (ext Y i j b O' k (Formalism.MainNotions.IntegralHeckeForms.eThPMt Y i j b k Q ψ)).map (toFrac _ _ O') := by
  rw [Formalism.MainNotions.IntegralHeckeForms.eThPMt, ← Submodule.span_eq ((Y.MtLat i j b k Q ψ).map (Y.thP i j b k Q ψ)),
    ← span_incl_map, Submodule.map_coe, Set.image_image]
  rfl
end GlobalTheory.ExportCompare
