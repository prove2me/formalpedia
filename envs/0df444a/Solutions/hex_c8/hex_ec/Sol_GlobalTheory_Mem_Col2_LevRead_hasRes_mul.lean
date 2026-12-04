-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.hasRes_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:17.418138+00:00
-- url     : https://prove2.me/submissions/d3b8093c-2e0d-4824-a11b-aecff3895564

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_3e.hex_0b.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_le
import Theorems.hex_12.hex_50.Thm_GlobalTheory_Mem_Col2_hasRes_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {z z' : P.adicCompletion E} {c c' : 𝓞 E ⧸ P.asIdeal} (h : HasRes P z c) (h' : HasRes P z' c') :
    HasRes P (z * z') (c * c') := by
  have h0 := hasRes_le h
  obtain ⟨r, rfl, hr⟩ := h
  obtain ⟨r', rfl, hr'⟩ := h'
  have h1 := hasRes_le (hasRes_coe P r')
  refine ⟨r * r', map_mul _ _ _, ?_⟩
  rw [map_mul, map_mul]
  have e : ∀ a b a' b' : P.adicCompletion E, a * b - a' * b' = a * (b - b') + (a - a') * b' := fun _ _ _ _ => by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' h0).trans_lt hr'
  · rw [map_mul]
    exact (mul_le_of_le_one_right' h1).trans_lt hr
end GlobalTheory.Mem.Col2.LevRead
