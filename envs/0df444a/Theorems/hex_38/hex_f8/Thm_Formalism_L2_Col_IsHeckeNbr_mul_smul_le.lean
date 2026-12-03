-- Prove2me | Theorems.hex_38.hex_f8.Thm_Formalism_L2_Col_IsHeckeNbr_mul_smul_le
-- name    : Formalism.L2.Col.IsHeckeNbr.mul_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:34.299736+00:00
-- url     : https://prove2.me/theorems/38f899c4-7975-5c27-819a-64bc84610eb5
-- title:
--   Is Hecke Nbr: mul smul le
-- statement:
--   The Is Hecke Nbr construction uses the mul smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L29-L43

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.IsHeckeNbr.mul_smul_le {P : HeightOneSpectrum (𝓞 E)} {i : ℕ} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : IsHeckeNbr P.asIdeal i N N') :
    (P.asIdeal * (conjPrime₂ P).asIdeal) • N ≤ N' ∧ (P.asIdeal * (conjPrime₂ P).asIdeal) • N' ≤ N := by sorry
