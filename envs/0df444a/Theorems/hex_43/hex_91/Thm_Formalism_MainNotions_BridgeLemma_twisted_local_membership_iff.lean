-- Prove2me | Theorems.hex_43.hex_91.Thm_Formalism_MainNotions_BridgeLemma_twisted_local_membership_iff
-- name    : Formalism.MainNotions.BridgeLemma.twisted_local_membership_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:05:41.44742+00:00
-- url     : https://prove2.me/theorems/43914109-e48c-4706-ab69-d040b05f1912
-- title:
--   Bridge Lemma: twisted local membership iff
-- statement:
--   The Bridge Lemma construction uses the twisted local membership iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L784-L797
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L784-L797

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.twisted_local_membership_iff (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (hδ : δ p ≠ 0) (c : D.host.F) (hc : c ≠ 0)
    (hv : valuation (D.s.atP p).Fp ((D.s.atP p).ιF c) = valuation (D.s.atP p).Fp (δ p)) (ν s : ℕ) (t : D.host.E) :
    tMod δ p ν s t ∈ (M p).R ↔
      twist p s (algebraMap _ _ ((((D.s.atP p).ιF c) ^ ν)⁻¹) * (D.s.atP p).ιE t) *
        algebraMap _ _ (((gpart p : ℕ) : (D.s.atP p).Fp)⁻¹) ∈ (M p).R := by sorry
