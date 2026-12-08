-- Prove2me | solution 1 for GlobalTheory.FinPlLoc.smul_latV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:00:08.465481+00:00
-- url     : https://prove2.me/submissions/d27dca3e-a4a7-4807-81bc-beeb701997ba

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Theorems.hex_d2.hex_93.Thm_GlobalTheory_FinPlLoc_infPart_of_idAt
import Theorems.hex_ce.hex_15.Thm_GlobalTheory_FinPlLoc_eq_finIn
import Theorems.hex_64.hex_5d.Thm_GlobalTheory_FinPlLoc_placeIdempotent_integral_smul_mem_latticeCompletionAtPlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
namespace GlobalTheory.FinPlLoc
theorem _root_.solution {S : HSp D} {L : Lat S} {P : Pl D → Prop} (v : Pl D) {e : AE D} (he : e ∈ intAt D (· = v))
    {y : Fin S.rank → AE D} (hy : y ∈ latV S L P) : e • y ∈ latV S L (· = v) := by
  have he1 : idem D (· = v) * e = e := (mem_idAt_iff _ e).1 he.1
  have he2 : e = finIn D (finPart D e) := eq_finIn (infPart_of_idAt he.1)
  have : e = idem D (· = v) * finIn D (finPart D e) := by rw [← he2, he1]
  rw [this]
  exact placeIdempotent_integral_smul_mem_latticeCompletionAtPlace v he.2 hy
end GlobalTheory.FinPlLoc
