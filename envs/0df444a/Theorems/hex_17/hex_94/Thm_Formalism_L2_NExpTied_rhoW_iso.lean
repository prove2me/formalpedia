-- Prove2me | Theorems.hex_17.hex_94.Thm_Formalism_L2_NExpTied_rhoW_iso
-- name    : Formalism.L2.NExpTied.rhoW_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:36:35.6568+00:00
-- url     : https://prove2.me/theorems/1794e423-e17c-5627-848a-55f9ef6eebe4
-- title:
--   NExp Tied: rho W iso
-- statement:
--   The NExp Tied construction uses the rho W iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L446-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L446-L455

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

theorem Formalism.L2.NExpTied.rhoW_iso {D : D7} (T T' : NExpTied D) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (hj : 1 ≤ j) (hjm : j ≤ D.R.m)
    (hsh : ∀ t : D.what₂.Tau, ∃ sh, D.naut.infG D.naut.etaT (embT D t) = {sh}) (hD : HWDet D i b) :
    ∃ e : T.Wt i j b ≃ₗ[FractionRing (D.ntw.O i)] T'.Wt i j b,
      ∀ γ x, e (T.rhoW i j b γ x) = T'.rhoW i j b γ (e x) := by sorry
