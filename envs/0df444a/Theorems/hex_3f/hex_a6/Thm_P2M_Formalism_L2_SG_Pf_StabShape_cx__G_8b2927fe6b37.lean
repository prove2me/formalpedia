-- Prove2me | Theorems.hex_3f.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_StabShape_cx__G_8b2927fe6b37
-- name    : P2M_Formalism_L2_SG_Pf_StabShape_cx__G_8b2927fe6b37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:41:34.696167+00:00
-- url     : https://prove2.me/theorems/3fa60219-0d16-5b10-a419-bcf6fe542ec6
-- title:
--   P2 M Formalism L2 SG Pf Stab Shape cx  G 8b2927fe6b37: P2 M Formalism L2 SG Pf Stab Shape cx  G 8b2927fe6b37
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Shape cx  G 8b2927fe6b37 construction uses the P2 M Formalism L2 SG Pf Stab Shape cx  G 8b2927fe6b37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L90-L96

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

theorem P2M_Formalism_L2_SG_Pf_StabShape_cx__G_8b2927fe6b37 (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (a b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    cx e (ρG e ι Dd a b) = Matrix.diagonal (fun i => ((e (Dd i)).1)⁻¹) *
      (sgnE E r * b * sgnE E r).map ((RingHom.fst F F).comp ((e : K →+* F × F).comp ι)) *
        Matrix.diagonal (fun i => (e (Dd i)).1) := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabShape».«cx_ρG» := P2M_Formalism_L2_SG_Pf_StabShape_cx__G_8b2927fe6b37
