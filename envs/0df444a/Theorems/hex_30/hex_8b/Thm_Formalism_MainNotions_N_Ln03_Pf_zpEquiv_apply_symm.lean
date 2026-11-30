-- Prove2me | Theorems.hex_30.hex_8b.Thm_Formalism_MainNotions_N_Ln03_Pf_zpEquiv_apply_symm
-- name    : Formalism.MainNotions.N.Ln03.Pf.zpEquiv_apply_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:41.812643+00:00
-- url     : https://prove2.me/theorems/308b1b1d-615c-51c2-9285-627158d98fa3
-- title:
--   Pf: zp Equiv apply symm
-- statement:
--   The Pf construction uses the zp Equiv apply symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L9-L12

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03

theorem Formalism.MainNotions.N.Ln03.Pf.zpEquiv_apply_symm {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) (x : ℤ_[q]) :
    zpEquiv h (zpEquiv h.symm x) = x := by sorry
