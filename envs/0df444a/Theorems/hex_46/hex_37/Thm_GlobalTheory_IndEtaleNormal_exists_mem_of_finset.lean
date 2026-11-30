-- Prove2me | Theorems.hex_46.hex_37.Thm_GlobalTheory_IndEtaleNormal_exists_mem_of_finset
-- name    : GlobalTheory.IndEtaleNormal.exists_mem_of_finset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:17.562658+00:00
-- url     : https://prove2.me/theorems/4637a073-1219-5153-9478-241f0b3d5770
-- title:
--   Ind Etale Normal: exists mem of finset
-- statement:
--   The Ind Etale Normal construction uses the exists mem of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtaleIsDomainIsIntegrallyClosed.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtaleIsDomainIsIntegrallyClosed.lean#L14-L19

import Mathlib
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_6c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleIsDomainIsIntegrallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.IndEtaleNormal
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

theorem GlobalTheory.IndEtaleNormal.exists_mem_of_finset (Si : ι → Subalgebra R S) (hmono : Monotone Si)
    (hcov : ∀ s : S, ∃ i, s ∈ Si i) (T : Finset S) : ∃ i, ∀ t ∈ T, t ∈ Si i := by sorry
