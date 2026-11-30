-- Prove2me | Theorems.hex_1f.hex_23.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_SSZ_int
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.SSZ_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:47:21.382129+00:00
-- url     : https://prove2.me/theorems/1f234090-f77f-5dee-97ae-3b7585c53971
-- title:
--   Symmetric Form Blocks: SSZ int
-- statement:
--   The Symmetric Form Blocks construction uses the SSZ int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemIntPolIff.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemIntPolIff.lean#L96-L103

import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_6b.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PadicIntegersEmbeddingMapPrime
import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {ι : ℚ_[p] →+* KK O} {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.SSZ_int (D : Formalism.GM.M.BlockData N) (x : MvPolynomial (Formalism.GM.M.BVar N r D.T.t) ℚ_[p])
    (hx : x ∈ D.SSZ p (r := r)) : x ∈ Formalism.GM.M.IntPol p (Formalism.GM.M.BVar N r D.T.t) := by sorry
