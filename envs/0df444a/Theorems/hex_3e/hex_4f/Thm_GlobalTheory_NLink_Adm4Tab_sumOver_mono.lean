-- Prove2me | Theorems.hex_3e.hex_4f.Thm_GlobalTheory_NLink_Adm4Tab_sumOver_mono
-- name    : GlobalTheory.NLink.Adm4Tab.sumOver_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:34:36.426579+00:00
-- url     : https://prove2.me/theorems/3e4f6fc2-974a-5403-9970-9c8a01709d92
-- title:
--   Adm4 Tab: sum Over mono
-- statement:
--   The Adm4 Tab construction uses the sum Over mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTableOfLocalBounds.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTableOfLocalBounds.lean#L21-L25

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_47.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherMore
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.Adm4Tab

theorem GlobalTheory.NLink.Adm4Tab.sumOver_mono (D : D7) (l : ℕ) (hl : l ≠ 0) {f g : HeightOneSpectrum (𝓞 D.host.E) → ℝ}
    (h : ∀ lam, f lam ≤ g lam) : TwistedPlaces.sumOver D l f ≤ TwistedPlaces.sumOver D l g := by sorry
