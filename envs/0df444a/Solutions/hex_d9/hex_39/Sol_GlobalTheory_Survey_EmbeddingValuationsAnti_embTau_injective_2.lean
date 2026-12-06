-- Prove2me | solution 2 for GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:44.044096+00:00
-- url     : https://prove2.me/submissions/8ac58948-db96-41ab-afa3-cf3dec366600

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_emb_injective
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting
namespace GlobalTheory.Survey.EmbeddingValuationsAnti
theorem _root_.solution (D : D7) : Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D) := fun _ _ h =>
  D.eTau.injective (Subtype.ext (emb_injective D h))
end GlobalTheory.Survey.EmbeddingValuationsAnti
