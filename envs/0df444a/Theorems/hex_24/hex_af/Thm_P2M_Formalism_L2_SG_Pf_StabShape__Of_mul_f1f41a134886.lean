-- Prove2me | Theorems.hex_24.hex_af.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_mul_f1f41a134886
-- name    : P2M_Formalism_L2_SG_Pf_StabShape__Of_mul_f1f41a134886
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:25:13.034814+00:00
-- url     : https://prove2.me/theorems/24af9c21-caa4-54af-9799-d5c70e94e4ae
-- title:
--   P2 M Formalism L2 SG Pf Stab Shape  Of mul f1f41a134886: P2 M Formalism L2 SG Pf Stab Shape  Of mul f1f41a134886
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Shape  Of mul f1f41a134886 construction uses the P2 M Formalism L2 SG Pf Stab Shape  Of mul f1f41a134886 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L159-L165

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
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

theorem P2M_Formalism_L2_SG_Pf_StabShape__Of_mul_f1f41a134886 {p : PlF D} (hA : Agree δ M p) (a b a' b' : MatR D) :
    ρOf δ M p (a * a') (b' * b) = ρOf δ M p a' b' * ρOf δ M p a b := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabShape».«ρOf_mul» := P2M_Formalism_L2_SG_Pf_StabShape__Of_mul_f1f41a134886
