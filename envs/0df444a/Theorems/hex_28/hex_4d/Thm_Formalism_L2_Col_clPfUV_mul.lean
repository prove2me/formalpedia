-- Prove2me | Theorems.hex_28.hex_4d.Thm_Formalism_L2_Col_clPfUV_mul
-- name    : Formalism.L2.Col.clPfUV_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:13.367166+00:00
-- url     : https://prove2.me/theorems/284d9497-9a41-5488-b3ec-591b71ab761f
-- title:
--   Col: cl Pf UV mul
-- statement:
--   The Col construction uses the cl Pf UV mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L401-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L401-L412

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPfUV_mul {K : Type} [Field K] (χ : kˣ →* Kˣ) (a b : k) : clPfUV χ (a * b) = clPfUV χ a * clPfUV χ b := by sorry
