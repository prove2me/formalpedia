-- Prove2me | Theorems.hex_1a.hex_74.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_frameMat_spec
-- name    : Formalism.L2.SG.RealObj.RealPhaseFrames.frameMat_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:13.183724+00:00
-- url     : https://prove2.me/theorems/1a74e856-9ce7-53a0-b58c-8e803d7ae331
-- title:
--   Real Phase Frames: frame Mat spec
-- statement:
--   The Real Phase Frames construction uses the frame Mat spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealPhaseFrames.lean#L52-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealPhaseFrames.lean#L52-L101

import Mathlib
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
import Definitions.hex_75.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RealPhaseFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames Formalism.L2.SG.Pf.PointMatrixPhases
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.RealPhaseFrames.frameMat_spec (e fd : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
    (hfe : ∀ a b, hJ ε (fd a) (e b) = if a = b then 1 else 0) (g : Matrix (Fin n) (Fin n) ℂ) (hg : InS e z g) :
    IsLoUni (frameMat ε e fd z g) ∧ ∀ a, g *ᵥ fam e z a = ∑ c, frameMat ε e fd z g a c • fam e z c := by sorry
