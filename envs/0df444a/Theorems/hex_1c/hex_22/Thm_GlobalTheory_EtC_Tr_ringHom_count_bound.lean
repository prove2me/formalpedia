-- Prove2me | Theorems.hex_1c.hex_22.Thm_GlobalTheory_EtC_Tr_ringHom_count_bound
-- name    : GlobalTheory.EtC.Tr.ringHom_count_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:43.661159+00:00
-- url     : https://prove2.me/theorems/1c2226e7-7e8c-5d78-80c4-0cc0ece220be
-- title:
--   Tr: ring Hom count bound
-- statement:
--   The Tr construction uses the ring Hom count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine.lean#L7-L45

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.ringHom_count_bound {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (hg : g.Finite) : ∃ n : ℕ, ∀ (K : Type) [Field K] (ψ : A →+* K) (φ : Fin (n + 1) → (B →+* K)),
      (∀ j, (φ j).comp g = ψ) → ¬ Function.Injective φ := by sorry
