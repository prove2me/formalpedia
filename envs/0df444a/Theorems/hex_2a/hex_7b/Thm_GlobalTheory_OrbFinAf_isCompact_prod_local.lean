-- Prove2me | Theorems.hex_2a.hex_7b.Thm_GlobalTheory_OrbFinAf_isCompact_prod_local
-- name    : GlobalTheory.OrbFinAf.isCompact_prod_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:01.588738+00:00
-- url     : https://prove2.me/theorems/2a7b031c-63d6-509e-aebd-5d0ef29c57a5
-- title:
--   Orb Fin Af: is Compact prod local
-- statement:
--   The Orb Fin Af construction uses the is Compact prod local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L121-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L121-L232

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_5e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
open CompactOrbitVectors

theorem GlobalTheory.OrbFinAf.isCompact_prod_local : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (D : ∀ v : AwayP p, Set (Gv G v)),
    (∀ v, IsCompact (D v)) → (∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), D v ⊆ IntV G v) →
    IsCompact {g : G.GAf | ∀ v, piV G v g ∈ D v} := by sorry
