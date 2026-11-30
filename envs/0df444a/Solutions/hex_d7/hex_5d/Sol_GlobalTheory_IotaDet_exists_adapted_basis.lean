-- Prove2me | solution 1 for GlobalTheory.IotaDet.exists_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:31.370768+00:00
-- url     : https://prove2.me/submissions/2fc6b760-c903-4b5f-bac7-610675a1c19f

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {C V : Type} [Field C] [AddCommGroup V] [Module C V]
    [FiniteDimensional C V] (K : Submodule C V) {N : ℕ} (hN : Module.finrank C V = N) :
    ∃ x : Module.Basis (Fin N) C V, ∀ i : Fin N, (i : ℕ) < Module.finrank C K → x i ∈ K := by
  obtain ⟨K', hK⟩ := K.exists_isCompl
  have hd := Submodule.finrank_add_eq_of_isCompl hK
  rw [hN] at hd
  subst hd
  refine ⟨(((Module.finBasis C K).prod (Module.finBasis C K')).map
    (Submodule.prodEquivOfIsCompl K K' hK)).reindex finSumFinEquiv, fun i hi => ?_⟩
  have : i = Fin.castAdd _ ⟨i, hi⟩ := Fin.ext rfl
  rw [this, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.map_apply]
  simp [Module.Basis.prod_apply]
end GlobalTheory.IotaDet
