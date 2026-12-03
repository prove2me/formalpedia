-- Prove2me | Theorems.hex_16.hex_a7.Thm_Formalism_MainNotions_N_KRow_mkK_inj
-- name    : Formalism.MainNotions.N.KRow.mkK_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:45:35.896935+00:00
-- url     : https://prove2.me/theorems/16a7e363-623c-5f4e-8c38-77d8ca2812a3
-- title:
--   KRow: mk K inj
-- statement:
--   The KRow construction uses the mk K inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FinDimOfLat.lean#L244-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FinDimOfLat.lean#L244-L250

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
import Definitions.hex_4e.hex_80.Def_Formalism_AdmissibleDesigns_FinDimOfLat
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRow
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
variable {O : Type} [CommRing O] [IsDomain O] {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.MainNotions.N.KRow.mkK_inj [Module.Free O M] : Function.Injective (mkK (O := O) (M := M)) := by sorry
