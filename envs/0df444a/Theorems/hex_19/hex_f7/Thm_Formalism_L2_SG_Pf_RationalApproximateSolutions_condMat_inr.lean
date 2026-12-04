-- Prove2me | Theorems.hex_19.hex_f7.Thm_Formalism_L2_SG_Pf_RationalApproximateSolutions_condMat_inr
-- name    : Formalism.L2.SG.Pf.RationalApproximateSolutions.condMat_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:35:44.900703+00:00
-- url     : https://prove2.me/theorems/19f77455-533f-5cf6-9f19-0e3d25734c11
-- title:
--   Rational Approximate Solutions: cond Mat inr
-- statement:
--   The Rational Approximate Solutions construction uses the cond Mat inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfSolApprox.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfSolApprox.lean#L33-L46

import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
import Definitions.hex_8a.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfSolApprox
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RationalApproximateSolutions
variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Field L]

theorem Formalism.L2.SG.Pf.RationalApproximateSolutions.condMat_inr (lv : ι → ℕ) (k : ℕ) (G G' : Matrix ι ι K) (f : K →+* L) (z : ι × ι → L) (i j : ι) :
    ((condMat lv k G G').map f *ᵥ z) (Sum.inr (i, j)) =
      if lv j < lv i + 1 then (G'.map f * matOf z * G.map f) i j else 0 := by sorry
