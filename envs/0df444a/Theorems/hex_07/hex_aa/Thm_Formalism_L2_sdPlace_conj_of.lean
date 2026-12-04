-- Prove2me | Theorems.hex_07.hex_aa.Thm_Formalism_L2_sdPlace_conj_of
-- name    : Formalism.L2.sdPlace_conj_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:27.809874+00:00
-- url     : https://prove2.me/theorems/07aa806b-d837-5654-b67b-46595c950929
-- title:
--   L2: sd Place conj of
-- statement:
--   The L2 construction uses the sd Place conj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L341-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L341-L346

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}

theorem Formalism.L2.sdPlace_conj_of (D : D7) (C : NChoice D) (hstar : ∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0)
    (w : D.what₂.places.Pl) (h1 : C.twI (D.what₂.places.conj w) = C.twI w)
    (h2 : C.sd (D.what₂.places.conj w) = !C.sd w) (h : SidePl D w (C.twI w) (C.sd w)) :
    SidePl D (D.what₂.places.conj w) (C.twI (D.what₂.places.conj w)) (C.sd (D.what₂.places.conj w)) := by sorry
