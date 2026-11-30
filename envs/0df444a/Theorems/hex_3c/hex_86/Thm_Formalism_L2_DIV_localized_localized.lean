-- Prove2me | Theorems.hex_3c.hex_86.Thm_Formalism_L2_DIV_localized_localized
-- name    : Formalism.L2.DIV.localized_localized
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:06:13.260164+00:00
-- url     : https://prove2.me/theorems/3c86d5ca-5818-44ae-b9c8-9078b44abd11
-- title:
--   DIV: localized localized
-- statement:
--   The DIV construction uses the localized localized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L33-L37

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

theorem Formalism.L2.DIV.localized_localized (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) W) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L := by sorry
