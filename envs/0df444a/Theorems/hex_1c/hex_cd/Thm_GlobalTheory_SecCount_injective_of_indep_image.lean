-- Prove2me | Theorems.hex_1c.hex_cd.Thm_GlobalTheory_SecCount_injective_of_indep_image
-- name    : GlobalTheory.SecCount.injective_of_indep_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:48.049885+00:00
-- url     : https://prove2.me/theorems/1ccd80f3-caea-5294-a02a-9e686869603b
-- title:
--   Sec Count: injective of indep image
-- statement:
--   The Sec Count construction uses the injective of indep image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L9-L26

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial

theorem GlobalTheory.SecCount.injective_of_indep_image {K Γ L ι : Type} [Field K] [CommRing Γ] [IsDomain Γ] [Algebra K Γ] [CommRing L]
    [Algebra K L] [Finite ι] (b : ι → Γ) (hΓ : Algebra.trdeg K Γ ≤ Cardinal.mk ι) (ψ : Γ →ₐ[K] L)
    (hb' : AlgebraicIndependent K (ψ ∘ b)) : Function.Injective ψ := by sorry
