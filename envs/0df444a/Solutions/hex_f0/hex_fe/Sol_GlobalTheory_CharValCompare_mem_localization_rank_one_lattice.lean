-- Prove2me | solution 1 for GlobalTheory.CharValCompare.mem_localization_rank_one_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:28.55309+00:00
-- url     : https://prove2.me/submissions/528356ea-23ec-4622-8f12-774a8139feac

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [NumberField E] [StarRing E]
namespace GlobalTheory.CharValCompare
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (I : Submodule (𝓞 E) E) (x : Sp E 1) :
    x ∈ localization₂ P.asIdeal (lat1 I) ↔ x 0 ∈ localization₂ P.asIdeal I := Iff.rfl
end GlobalTheory.CharValCompare
