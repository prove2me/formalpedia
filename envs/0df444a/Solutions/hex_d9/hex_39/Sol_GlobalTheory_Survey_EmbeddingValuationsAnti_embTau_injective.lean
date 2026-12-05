-- Prove2me | solution 1 for GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:53:46.09983+00:00
-- url     : https://prove2.me/submissions/283d8b8a-812b-4b3a-af40-12dbfe9cf632

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_emb_injective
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
theorem solution (D : D7) : Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D) := by
  exact fun _ _ h =>
  D.eTau.injective (Subtype.ext (emb_injective D h))
