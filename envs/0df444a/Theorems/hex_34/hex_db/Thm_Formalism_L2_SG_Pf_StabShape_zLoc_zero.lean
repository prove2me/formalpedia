-- Prove2me | Theorems.hex_34.hex_db.Thm_Formalism_L2_SG_Pf_StabShape_zLoc_zero
-- name    : Formalism.L2.SG.Pf.StabShape.zLoc_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:59.786289+00:00
-- url     : https://prove2.me/theorems/34db69ff-b141-5dbf-a1e4-f69e172c6f89
-- title:
--   Stab Shape: z Loc zero
-- statement:
--   The Stab Shape construction uses the z Loc zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L260-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L260-L262

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
variable (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.StabShape.zLoc_zero {E K : Type*} [Field E] [CommRing K] {r : ℕ} (ι : E →+* K) (cj : K →+* K) (Dd : Fin (r + 1) → K) :
    zLoc ι cj Dd (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) = 0 := by sorry
