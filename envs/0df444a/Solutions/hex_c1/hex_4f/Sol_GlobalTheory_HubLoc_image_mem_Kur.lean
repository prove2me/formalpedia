-- Prove2me | solution 1 for GlobalTheory.HubLoc.image_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:55.504046+00:00
-- url     : https://prove2.me/submissions/df16698b-e3cd-4bf3-86a9-c6e6026065bc

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_c2.hex_24.Thm_Formalism_HC_HostRaw_image_mem_of_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions.Loc
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
namespace GlobalTheory.HubLoc
theorem _root_.solution (hlN : ¬ l ∣ H.condN) (x : H.E) : J x ∈ MaximalUnramifiedExtension l :=
  H.toHostRaw.image_mem_of_roots J (MaximalUnramifiedExtension l).toSubfield (fun _ hy => IntermediateField.subset_adjoin _ _
    ⟨H.condN, Nat.pos_of_ne_zero H.toHostRaw.condN_ne_zero, hlN, hy⟩) x
end GlobalTheory.HubLoc
