-- Prove2me | Theorems.hex_21.hex_4d.Thm_Formalism_L2_SG_Pf_zhat_move
-- name    : Formalism.L2.SG.Pf.zhat_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:05:57.778909+00:00
-- url     : https://prove2.me/theorems/214da5bd-1b13-5a4e-9240-8972a8f103ea
-- title:
--   Pf: zhat move
-- statement:
--   The Pf construction uses the zhat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L527-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L527-L540

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.zhat_move {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') {s : S.V ≃ₗ[E] S.V}
    (hs : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) {uu u' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (h1 : ∀ b, s (frame F b) = ∑ c, uu c b • frame F c) (h2 : ∀ b, s (frame F' b) = ∑ c, u' c b • frame F' c) :
    ZhatL F F' = uu.conjTranspose * ZhatL F F' * u' := by sorry
