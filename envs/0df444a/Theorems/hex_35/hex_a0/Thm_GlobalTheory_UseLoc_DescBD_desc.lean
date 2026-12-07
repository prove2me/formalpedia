-- Prove2me | Theorems.hex_35.hex_a0.Thm_GlobalTheory_UseLoc_DescBD_desc
-- name    : GlobalTheory.UseLoc.DescBD.desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:13.566397+00:00
-- url     : https://prove2.me/theorems/35a04005-87d1-55a1-8c7e-6d8356d9fe06
-- title:
--   Desc BD: desc
-- statement:
--   The Desc BD construction uses the desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryDescentEnlargementCoefficients.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryDescentEnlargementCoefficients.lean#L109-L118

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
import Definitions.hex_eb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDescentEnlargementCoefficients
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.DescBD
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.UseLoc.DescBD.desc {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) {Γ : Type} [Group Γ] {k : ℕ}
    (N : Γ →* Matrix (Fin k) (Fin k) ↥(OL LL))
    (z : Γ → (Fin k → ↥LL.1) ⧸ stdG ↥(OL LL) ↥LL.1 k)
    (hz : (fun g => liftQ h k (z g)) ∈
      BD (stdLatG (O := ↥(OL LL')) (LL := ↥LL'.1) Subtype.val_injective (mapM (incO h) N))) :
    z ∈ BD (stdLatG (O := ↥(OL LL)) (LL := ↥LL.1) Subtype.val_injective N) := by sorry
