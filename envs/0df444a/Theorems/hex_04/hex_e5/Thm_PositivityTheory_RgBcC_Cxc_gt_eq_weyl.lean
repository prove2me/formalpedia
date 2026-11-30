-- Prove2me | Theorems.hex_04.hex_e5.Thm_PositivityTheory_RgBcC_Cxc_gt_eq_weyl
-- name    : PositivityTheory.RgBcC.Cxc.gt_eq_weyl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:20:12.247785+00:00
-- url     : https://prove2.me/theorems/04e5fb53-79ee-5493-8425-5669025fa52d
-- title:
--   Cxc: gt eq weyl
-- statement:
--   The Cxc construction uses the gt eq weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/DeterminantPowerSmoothness/GtCharZero.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/DeterminantPowerSmoothness/GtCharZero.lean#L36-L54

import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_2a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_GtCharZero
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
open ReciprocityTheory.ChartRestriction.TR.Weyl (gtChar alt delta wden interl wsum)
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxc
open PositivityTheory.RgTw (Mat)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxc.gt_eq_weyl (lam : Fin n → ℤ) (hlam : Antitone lam) (t : Fin n → ℂ) (ht : ∀ a, t a ≠ 0)
    (hinj : Function.Injective t) : gtChar n lam t = weylChar lam t := by sorry
