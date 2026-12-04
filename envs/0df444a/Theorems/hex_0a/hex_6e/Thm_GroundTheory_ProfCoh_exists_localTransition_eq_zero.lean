-- Prove2me | Theorems.hex_0a.hex_6e.Thm_GroundTheory_ProfCoh_exists_localTransition_eq_zero
-- name    : GroundTheory.ProfCoh.exists_localTransition_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:23.995686+00:00
-- url     : https://prove2.me/theorems/0a6ee1e9-e287-5f0f-adda-7ed707a550d4
-- title:
--   Prof Coh: exists local Transition eq zero
-- statement:
--   The Prof Coh construction uses the exists local Transition eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L273-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L273-L288

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
set_option maxHeartbeats 4000000

theorem GroundTheory.ProfCoh.exists_localTransition_eq_zero (n : ℕ) (p : GLevel K) (y : cohomology (localLevelRep ι p.1) n)
    (hy : (localInfl ι p.1 n).hom y = 0) :
    ∃ (q : GLevel K) (h : p ≤ q), (haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
      (localTransition K p.1 q.1 (placeOfEmbedding ι p.1) (placeOfEmbedding ι q.1) n).hom y) = 0 := by sorry
