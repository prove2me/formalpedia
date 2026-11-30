-- Prove2me | Theorems.hex_47.hex_b7.Thm_Formalism_L2_NExpTied_delU_ne_one
-- name    : Formalism.L2.NExpTied.delU_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:31.766587+00:00
-- url     : https://prove2.me/theorems/47b7a2eb-c7aa-532d-8d07-edee485b2b36
-- title:
--   NExp Tied: del U ne one
-- statement:
--   The NExp Tied construction uses the del U ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L314-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L314-L323

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt

theorem Formalism.L2.NExpTied.delU_ne_one {D : D7} (T : NExpTied D) {i : D.ntw.Tw} {Q : Finset (PlE D.host)} {M : ℕ}
    (hQ : NX.AdmQ D i Q M) (hM : 1 ≤ M) {P : PlE D.host} (hP : P ∈ Q)
    (A : ValuationSubring D.nd.Om) (hA : IsPlaceOver A P) : D.nexp.delU i Q M ≠ 1 := by sorry
