-- Prove2me | solution 1 for GlobalTheory.ExportCompare.isLattice_inside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:29.591051+00:00
-- url     : https://prove2.me/submissions/9d3164f3-be88-4329-b808-a3995487073c

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_ExportCompare_map_inside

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
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {W : Type} [AddCommGroup W] [Module (FractionRing R) W] [Module R W]
  [IsScalarTower R (FractionRing R) W]
namespace GlobalTheory.ExportCompare
theorem _root_.solution {V : Submodule (FractionRing R) W} {L : Submodule R W} (h : ToricLatticeDenominators.IsLatIn V L) :
    Submodule.IsLattice (FractionRing R) (inside V L) := by
  have hinj : Function.Injective (V.subtype.restrictScalars R) := V.injective_subtype
  constructor
  · apply Submodule.fg_of_fg_map_injective _ hinj
    rw [map_inside h]; exact h.1
  · apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top]
    have : V.subtype '' (inside V L : Set V) = L := by
      conv_rhs => rw [← map_inside h]
      rfl
    rw [this, h.2]
end GlobalTheory.ExportCompare
