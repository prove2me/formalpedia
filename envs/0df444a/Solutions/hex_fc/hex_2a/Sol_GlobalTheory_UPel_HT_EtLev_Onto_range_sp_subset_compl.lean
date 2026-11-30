-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.Onto.range_sp_subset_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:07:14.430682+00:00
-- url     : https://prove2.me/submissions/95bb31f7-413e-4c37-b572-2eb06b7e446a

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_e0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenCondOnto
import Theorems.hex_92.hex_f4.Thm_GlobalTheory_UPel_HT_EtLev_Onto_range_sp_subset_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.EtLev.Onto
namespace GlobalTheory.UPel.HT.EtLev.Onto
theorem _root_.solution {k : Type} [Field k] {X : Scheme.{0}} (f : Sp k ⟶ X) (U : Set X) :
    Set.range f ⊆ Uᶜ ↔ ¬ Set.range f ⊆ U := by
  haveI : Unique (Sp k) := inferInstanceAs (Unique (PrimeSpectrum k))
  rw [range_sp_subset_iff, range_sp_subset_iff]
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩
    rw [Subsingleton.elim t' t] at ht'
    exact ht ht'
  · intro h
    exact ⟨default, fun h' => h ⟨default, h'⟩⟩
end GlobalTheory.UPel.HT.EtLev.Onto
