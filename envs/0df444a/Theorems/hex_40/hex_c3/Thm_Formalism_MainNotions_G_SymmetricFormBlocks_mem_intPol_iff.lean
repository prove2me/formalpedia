-- Prove2me | Theorems.hex_40.hex_c3.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_mem_intPol_iff
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.mem_intPol_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:52:07.859029+00:00
-- url     : https://prove2.me/theorems/40c3f0c8-1ede-5e70-9cb2-17f78878e326
-- title:
--   Symmetric Form Blocks: mem int Pol iff
-- statement:
--   The Symmetric Form Blocks construction uses the mem int Pol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemIntPolIff.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemIntPolIff.lean#L62-L63

import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_6b.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PadicIntegersEmbeddingMapPrime
import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Theorems.hex_24.hex_7d.Thm_Formalism_InvariantFactorPaths_PW_LatticeBasis_mem_intPol_iff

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.mem_intPol_iff {σ : Type} (F : MvPolynomial σ ℚ_[p]) :
    F ∈ Formalism.GM.M.IntPol p σ ↔ F ∈ (intMap (p := p) σ).range := by sorry
