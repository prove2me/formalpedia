-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.mem_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:52:35.190385+00:00
-- url     : https://prove2.me/submissions/9231fc9d-7ce5-4681-95fb-21b1d17bb3bf

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} {y : GL (Fin n) R} :
    y ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R) ↔
      (∀ i j, i < j → (y : Matrix (Fin n) (Fin n) R) i j = 0) ∧ ∀ i, (y : Matrix (Fin n) (Fin n) R) i i = 1 := by
  rw [← inv_mem_iff, Subgroup.mem_comap, mem_unipB]
  exact ⟨fun h => ⟨fun i j hij => h.1 j i hij, h.2⟩, fun h => ⟨fun i j hij => h.1 j i hij, h.2⟩⟩
end UpperTheory.V.Hi.GlAx
