-- Prove2me | Theorems.hex_18.hex_2e.Thm_GlobalTheory_CompanionTheory_EtaleLift_exists_lift_hom
-- name    : GlobalTheory.CompanionTheory.EtaleLift.exists_lift_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:33:01.572674+00:00
-- url     : https://prove2.me/theorems/182e3979-88d6-5d10-8aca-09df40ac0ce3
-- title:
--   Etale Lift: exists lift hom
-- statement:
--   The Etale Lift construction uses the exists lift hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEtaleLiftOfSurjective.lean#L128-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEtaleLiftOfSurjective.lean#L128-L223

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct

theorem GlobalTheory.CompanionTheory.EtaleLift.exists_lift_hom {P Q Qb R : Type} [CommRing P] [CommRing Q] [CommRing Qb] [CommRing R]
    (ρ : P →+* R) (μ : P →+* Qb) (π : Q →+* Qb) (hs : Function.Surjective π) (hρ : ρ.Etale) :
    ∃ (D : Type) (_ : CommRing D) (q : Q →+* D), q.Etale ∧ ∀ L : Ideal D, L = (RingHom.ker π).map q →
      ∃ (jb : Qb →+* D ⧸ L) (j : R →+* D ⧸ L), (∀ x, jb (π x) = Ideal.Quotient.mk L (q x)) ∧
        j.comp ρ = jb.comp μ ∧
        ∀ (B : Type) [CommRing B] (u : Qb →+* B) (g : R →+* B), g.comp ρ = u.comp μ →
          ∃! w : (D ⧸ L) →+* B, w.comp jb = u ∧ w.comp j = g := by sorry
