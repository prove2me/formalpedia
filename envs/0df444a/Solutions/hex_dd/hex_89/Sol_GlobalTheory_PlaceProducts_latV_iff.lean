-- Prove2me | solution 1 for GlobalTheory.PlaceProducts.latV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:29.397841+00:00
-- url     : https://prove2.me/submissions/7dad0434-bb4c-4e93-bf1e-26243c75ab07

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_5d.hex_db.Thm_GlobalTheory_PlaceProducts_pe_mul_of_mem
import Theorems.hex_a8.hex_38.Thm_GlobalTheory_PlaceProducts_latV_le
import Theorems.hex_9e.hex_e4.Thm_GlobalTheory_PlaceProducts_pe_smul_latV
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical Matrix
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.PlaceProducts
theorem _root_.solution (S : HSp D) (L : Lat S) {P : Pl D → Prop} {v : Pl D} (hv : P v) {z : Fin S.rank → AE D}
    (hz : ∀ i, z i ∈ idAt D (· = v)) : z ∈ latV S L P ↔ z ∈ latV S L (· = v) := by
  refine ⟨fun h => ?_, fun h => latV_le S L hv h⟩
  have he : pe D v • z = z := funext fun i => pe_mul_of_mem (hz i)
  rw [← he]; exact pe_smul_latV S L P v h
end GlobalTheory.PlaceProducts
