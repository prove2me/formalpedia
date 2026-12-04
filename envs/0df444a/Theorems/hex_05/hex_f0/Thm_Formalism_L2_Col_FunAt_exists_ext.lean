-- Prove2me | Theorems.hex_05.hex_f0.Thm_Formalism_L2_Col_FunAt_exists_ext
-- name    : Formalism.L2.Col.FunAt.exists_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:16:19.01205+00:00
-- url     : https://prove2.me/theorems/05f0b6a6-c7c1-5331-ac54-15a51a1344ff
-- title:
--   Fun At: exists ext
-- statement:
--   The Fun At construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoOwed.lean#L35-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoOwed.lean#L35-L70

import Mathlib
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_47.hex_2e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourConstruct
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.FunAt.exists_ext (N : Submodule (𝓞 E) (Sp E n)) (P : HeightOneSpectrum (𝓞 E))
    (f0 : N →ₗ[𝓞 E] (𝓞 E ⧸ P.asIdeal)) : ∃ F : Sp E n → 𝓞 E ⧸ P.asIdeal,
      FunAt P N F ∧ ∀ x (hx : x ∈ N), F x = f0 ⟨x, hx⟩ := by sorry
