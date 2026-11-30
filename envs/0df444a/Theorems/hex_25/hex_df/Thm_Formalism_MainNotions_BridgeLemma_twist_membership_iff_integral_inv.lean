-- Prove2me | Theorems.hex_25.hex_df.Thm_Formalism_MainNotions_BridgeLemma_twist_membership_iff_integral_inv
-- name    : Formalism.MainNotions.BridgeLemma.twist_membership_iff_integral_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:42.736543+00:00
-- url     : https://prove2.me/theorems/25df2f12-d3cf-5b76-b367-84327e99d624
-- title:
--   Bridge Lemma: twist membership iff integral inv
-- statement:
--   The Bridge Lemma construction uses the twist membership iff integral inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L573-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L573-L594

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.twist_membership_iff_integral_inv (p : PlF D) (Mp : Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hO : Mp.L.O = (D.s.atP p).O)
    (hm : (Mp.split = none ∧ (D.s.atP p).split = none) ∨
      ∃ g sg, Mp.split = some g ∧ (D.s.atP p).split = some sg ∧ g.e = sg.e ∧ g.q = sg.q) (s : ℕ) (X : (D.s.atP p).Ep) :
    twist p s X * algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp) ∈ Mp.R ↔
      algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp) * X ∈ (D.s.atP p).O ∧
      (X - (-1) ^ s * (D.s.atP p).cj X) ∈ (D.s.atP p).O := by sorry
