-- Prove2me | Theorems.hex_46.hex_95.Thm_Formalism_MainNotions_G_Inhab_mem_span_one
-- name    : Formalism.MainNotions.G.Inhab.mem_span_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:17:40.800972+00:00
-- url     : https://prove2.me/theorems/46951393-fb83-5061-aa68-5ae2861874cb
-- title:
--   Inhab: mem span one
-- statement:
--   The Inhab construction uses the mem span one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataRank.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataRank.lean#L13-L20

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

theorem Formalism.MainNotions.G.Inhab.mem_span_one {σ : Type} (F : MvPolynomial σ K) :
    F ∈ Submodule.span R {(1 : MvPolynomial σ K)} ↔ ∃ a : R, F = C (algebraMap R K a) := by sorry
