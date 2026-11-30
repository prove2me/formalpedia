-- Prove2me | Theorems.hex_3e.hex_0e.Thm_GlobalTheory_ConjStabiliserHaar_gramR_mv
-- name    : GlobalTheory.ConjStabiliserHaar.gramR_mv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:23:35.400143+00:00
-- url     : https://prove2.me/theorems/3e0ecaf4-62d9-5580-b172-d34826bc6527
-- title:
--   Conj Stabiliser Haar: gram R mv
-- statement:
--   The Conj Stabiliser Haar construction uses the gram R mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimilitudeConjPreservesUnitaryHaarAtFinitePlace.lean#L231-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimilitudeConjPreservesUnitaryHaarAtFinitePlace.lean#L231-L239

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariantStatement
import Definitions.hex_84.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ConjStabiliserHaar
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n a : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.ConjStabiliserHaar.gramR_mv (u : Matrix (Fin a) (Fin a) (R ⊗[F] E)) (X : Fin a → Fin n → R ⊗[F] E) :
    gramR R σ J (mv u X) = (u.map (sigR R σ)).transpose * gramR R σ J X * u := by sorry
