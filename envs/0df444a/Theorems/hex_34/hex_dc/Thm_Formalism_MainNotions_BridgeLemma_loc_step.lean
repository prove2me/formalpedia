-- Prove2me | Theorems.hex_34.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_loc_step
-- name    : Formalism.MainNotions.BridgeLemma.loc_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:57:24.075126+00:00
-- url     : https://prove2.me/theorems/34dcf574-78fc-537b-a15a-30c926b38fbe
-- title:
--   Bridge Lemma: loc step
-- statement:
--   The Bridge Lemma construction uses the loc step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L79-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L79-L114

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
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
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.loc_step (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h1 : adm1 D) (m s : ℕ) (hs : 1 ≤ s) (hne : ¬ (m + s = D.R.rS + 1 ∧ s = 1))
    (T T' : ℕ) (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0) (p : PlF D)
    (hloc : locK M δ T T' p (m + s) (ptApp h t ht s hs) (ptApp h' t' ht' s hs) ≠ 0) :
    tModInv δ p (nu D.R.rS (m + 1) (m + s)) s (t⁻¹ - t'⁻¹) ∈ (M p).R := by sorry
