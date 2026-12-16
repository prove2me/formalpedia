-- Prove2me | solution 1 for DomainMorphisms.candidateMap_spec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:29.214854+00:00
-- url     : https://prove2.me/submissions/168db6fd-d202-4414-bd10-ee9a1e79419e

import Mathlib
import Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs
namespace DomainMorphisms
variable (S : Type) [CompleteBooleanAlgebra S]
theorem _root_.solution (DX DY : ExperimentalDomain S) (sX : S) :
    sX ≤ candidateMap S DX DY sX ∧
      ∀ sY ∈ DY.carrier, sX ≤ sY → candidateMap S DX DY sX ≤ sY := by
  refine ⟨le_sInf fun b hb => hb.2, fun sY hY h => sInf_le ⟨hY, h⟩⟩
end DomainMorphisms
