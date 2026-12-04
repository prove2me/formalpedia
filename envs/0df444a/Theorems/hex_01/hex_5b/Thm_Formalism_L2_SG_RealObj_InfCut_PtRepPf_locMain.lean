-- Prove2me | Theorems.hex_01.hex_5b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_locMain
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.locMain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:33.787514+00:00
-- url     : https://prove2.me/theorems/015b661d-8faf-5d26-af37-c691f0c02045
-- title:
--   Pt Rep Pf: loc Main
-- statement:
--   The Pt Rep Pf construction uses the loc Main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L268-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L268-L288

import Mathlib
import Definitions.hex_8a.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfC
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.locMain (A B : Fr ε r k) (he : B.e = A.e) (i0 : Fin k) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hG : 0 < Gv A.T B.T Z) (sc : ℝ) (hsc : 0 < sc) :
    ∃ g : Formalism.REAL.UJ ε, Zhat ε (fam A.e A.z) (fam A.e B.z) (uMat g) = Z ∧
      ∃ φ : ℂ, star φ * φ = 1 ∧
        IsDFrame ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g) (uMat g⁻¹) A.wb B.wb i0 i0 1
          (Matrix.diagonal fun i => if i = i0 then φ else 1) := by sorry
