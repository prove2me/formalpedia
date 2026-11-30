-- Prove2me | Theorems.hex_44.hex_c1.Thm_Formalism_L2_NCov_etaAt_noGood
-- name    : Formalism.L2.NCov.etaAt_noGood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:12.072183+00:00
-- url     : https://prove2.me/theorems/44c174ea-4b0b-58e9-9284-b934f2440ffe
-- title:
--   NCov: eta At no Good
-- statement:
--   The NCov construction uses the eta At no Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L468-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L468-L476

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O]

theorem Formalism.L2.NCov.etaAt_noGood (T : Subalgebra O (End K V)) (Λ : Submodule O V) (G : Set (T →ₐ[O] O)) (l : ℕ)
    (𝔪 : Ideal T) (h : ∀ ψ ∈ G, cls ψ ≠ 𝔪) : etaAt T Λ G l 𝔪 = 0 := by sorry
