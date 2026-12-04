-- Prove2me | Theorems.hex_2e.hex_c7.Thm_P2M_Formalism_L2_SG_Pf_StabShape__G_mul_f72092d727bd
-- name    : P2M_Formalism_L2_SG_Pf_StabShape__G_mul_f72092d727bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:02.588612+00:00
-- url     : https://prove2.me/theorems/2ec71a10-db80-54d3-9983-78be7d195ac2
-- title:
--   P2 M Formalism L2 SG Pf Stab Shape  G mul f72092d727bd: P2 M Formalism L2 SG Pf Stab Shape  G mul f72092d727bd
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Shape  G mul f72092d727bd construction uses the P2 M Formalism L2 SG Pf Stab Shape  G mul f72092d727bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L132-L138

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
open Matrix
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_StabShape__G_mul_f72092d727bd (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (hx : ∀ i, (e (Dd i)).1 ≠ 0)
    (hy : ∀ i, (e (Dd i)).2 ≠ 0) (a b a' b' : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    ρG e ι Dd (a * a') (b' * b) = ρG e ι Dd a' b' * ρG e ι Dd a b := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabShape».«ρG_mul» := P2M_Formalism_L2_SG_Pf_StabShape__G_mul_f72092d727bd
