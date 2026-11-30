-- Prove2me | Theorems.hex_2a.hex_41.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_latE
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_latE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:13:00.940711+00:00
-- url     : https://prove2.me/theorems/2a416325-7b5f-52d3-9dd0-0edbdb0dddf6
-- title:
--   Pf: cc lat E
-- statement:
--   The Pf construction uses the cc lat E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L250-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L250-L268

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.cc_latE (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e.src)) ∧
    (∀ s : Fin n', IsLattice R.O (LeAt p R.ι R.σ R.w s.val e)) ∧
    (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e.tgt)) := by sorry
