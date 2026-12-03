-- Prove2me | Theorems.hex_22.hex_dc.Thm_Formalism_L2_Col_card_quot_iso
-- name    : Formalism.L2.Col.card_quot_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:55.005065+00:00
-- url     : https://prove2.me/theorems/22dca978-2495-5686-8b63-c61f499c0578
-- title:
--   Col: card quot iso
-- statement:
--   The Col construction uses the card quot iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L239-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L239-L277

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module

theorem Formalism.L2.Col.card_quot_iso {R k V : Type} [CommRing R] [Field k] [Fintype k] [Algebra R k]
    (hs : Function.Surjective (algebraMap R k)) [AddCommGroup V] [Module R V] [Module k V]
    [IsScalarTower R k V] [Finite V] (i : ℕ) :
    Nat.card {W : Submodule R V // Nonempty ((V ⧸ W) ≃ₗ[R] (Fin i → k))} =
      gaussBin (Fintype.card k) (finrank k V) i := by sorry
