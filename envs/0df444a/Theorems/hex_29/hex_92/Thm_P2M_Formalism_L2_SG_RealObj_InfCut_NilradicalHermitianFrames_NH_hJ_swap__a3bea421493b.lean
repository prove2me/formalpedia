-- Prove2me | Theorems.hex_29.hex_92.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_swap__a3bea421493b
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_swap__a3bea421493b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:42:56.617153+00:00
-- url     : https://prove2.me/theorems/299276db-c216-5a88-ba0d-938dbcf5965e
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Nilradical Hermitian Frames NH h J swap  a3bea421493b: P2 M Formalism L2 SG Real Obj Inf Cut Nilradical Hermitian Frames NH h J swap  a3bea421493b
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Nilradical Hermitian Frames NH h J swap  a3bea421493b construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Nilradical Hermitian Frames NH h J swap  a3bea421493b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SynthesizedVectorZPairing.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SynthesizedVectorZPairing.lean#L33-L36

import Mathlib
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Definitions.hex_3a.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SynthesizedVectorZPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
variable {n r k : ℕ} (ε : Fin n → Bool)
variable {ε}

theorem P2M_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_swap__a3bea421493b {ι : Type*} [DecidableEq ι] {x y : ι → Fin n → ℂ} (h : ∀ a b, hJ ε (x a) (y b) = if a = b then 1 else 0)
    (a b : ι) : hJ ε (y b) (x a) = if a = b then 1 else 0 := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«NilradicalHermitianFrames».«NH».«hJ_swapδ» := P2M_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_swap__a3bea421493b
