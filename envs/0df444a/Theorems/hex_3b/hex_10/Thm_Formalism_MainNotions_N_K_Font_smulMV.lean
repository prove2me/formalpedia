-- Prove2me | Theorems.hex_3b.hex_10.Thm_Formalism_MainNotions_N_K_Font_smulMV
-- name    : Formalism.MainNotions.N.K.Font.smulMV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:47:26.199677+00:00
-- url     : https://prove2.me/theorems/3b10c7de-aa75-5f20-909c-ed7f8a8c823a
-- title:
--   Font: smul MV
-- statement:
--   The Font construction uses the smul MV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L96-L99

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions

theorem Formalism.MainNotions.N.K.Font.smulMV {Kf : Type} [CommRing Kf] {n m : ℕ} (c : Kf) (M : Matrix (Fin n) (Fin m) Kf) (u : Fin m → Kf) :
    (c • M).mulVec u = c • M.mulVec u := by sorry
