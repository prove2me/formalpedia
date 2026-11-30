-- Prove2me | Theorems.hex_18.hex_15.Thm_Formalism_L2_DIV_localized_iInf
-- name    : Formalism.L2.DIV.localized_iInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:12:52.723783+00:00
-- url     : https://prove2.me/theorems/18152590-d447-5a31-b690-b9200867b072
-- title:
--   DIV: localized i Inf
-- statement:
--   The DIV construction uses the localized i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L371-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L371-L397

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]

theorem Formalism.L2.DIV.localized_iInf (Λ : HeightOneSpectrum (𝓞 K) → Submodule (𝓞 K) W) (Λ₀ : Submodule (𝓞 K) W) (d : 𝓞 K) (hd : d ≠ 0)
    (hcl : ∀ w, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Λ w) = Λ w)
    (h1 : ∀ w, ∀ x ∈ Λ w, d • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal Λ₀) (h2 : ∀ w, ∀ x ∈ Λ₀, d • x ∈ Λ w)
    (w : HeightOneSpectrum (𝓞 K)) : Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (⨅ w', Λ w') = Λ w := by sorry
