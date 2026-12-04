-- Prove2me | Theorems.hex_2b.hex_b4.Thm_Formalism_L2_SG_Pf_StabShape_mem_stabIntSet_iff
-- name    : Formalism.L2.SG.Pf.StabShape.mem_stabIntSet_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:22.914156+00:00
-- url     : https://prove2.me/theorems/2bb4d199-c92e-5ddd-96ed-292485aa542f
-- title:
--   Stab Shape: mem stab Int Set iff
-- statement:
--   The Stab Shape construction uses the mem stab Int Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L399-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L399-L411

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

theorem Formalism.L2.SG.Pf.StabShape.mem_stabIntSet_iff (hA : ∀ p, Agree δ M p) (w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)) (a : GLR D) :
    a ∈ stabIntSet D u u' δ M w ↔ IsLoUni (a : MatR D) ∧ ∃ b : MatR D, IsUpUni b ∧
      (a : MatR D) * ptMat w * b = ptMat w ∧
      ∀ p, Formalism.MainNotions.S.TieN.IntLow (M p) (lOf δ M p a b) ∧ Formalism.MainNotions.S.TieN.IntUp (M p) (ρOf δ M p a b) := by sorry
