-- Prove2me | Theorems.hex_1f.hex_e2.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_blockEmb_C
-- name    : Formalism.MainNotions.flipOneThree.Pf.tn_blockEmb_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:44.914886+00:00
-- url     : https://prove2.me/theorems/1fe27341-fa01-50df-999b-4a996432dcbf
-- title:
--   Pf: tn block Emb C
-- statement:
--   The Pf construction uses the tn block Emb C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L265-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L265-L268

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
open TensorProduct
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n'))

theorem Formalism.MainNotions.flipOneThree.Pf.tn_blockEmb_C (s : Fin n') (c : Kf) :
    blockEmb Kf (k := m + 1) (n := m + 1) s (C c) =
      algebraMap Kf (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) c := by sorry
