-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.ssn_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:37:09.866131+00:00
-- url     : https://prove2.me/submissions/92bcba3f-8572-4472-9a5b-55c53c1bd5db

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_ab.hex_03.Thm_GlobalTheory_HatNF_Den_mDrb
import Theorems.hex_13.hex_22.Thm_GlobalTheory_HatNF_Den_mDri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable {P : M.Par} (d : Q.NFData P A)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (hR : d.Rel) (l : ℕ) {f : A} (hf : f ∈ d.L.fns) : Commute (ssn d l) f := by
  obtain ⟨-, -, hSS, -⟩ := hR
  have hff := of_fns d.L hf
  exact ((fm_comm d.L (mDrb d.L) hff).mul_left (fm_comm d.L (mDri d.L) hff)).mul_left
    (hSS l f (Set.mem_union_left _ (Set.mem_union_left _ hf)))
end GlobalTheory.HatNF.Den
