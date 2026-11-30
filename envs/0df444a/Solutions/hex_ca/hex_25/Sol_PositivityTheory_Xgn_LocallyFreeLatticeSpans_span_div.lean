-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:47:12.940289+00:00
-- url     : https://prove2.me/submissions/d8eeef7b-1b16-40fd-9093-09ebb47df474

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
  (RC : Subalgebra o C)
  {V Vc : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Vc] [Module C Vc] [Module Ω Vc]
  [IsScalarTower Ω C Vc]
  {Z Zc : Type} [AddCommGroup Z] [Module Ω Z] [AddCommGroup Zc] [Module C Zc] [Module Ω Zc]
  [IsScalarTower Ω C Zc] (b : V →ₗ[Ω] Vc) (b' : Z →ₗ[Ω] Zc)
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution {c : Ω} (hc : c ≠ 0) (L : AddSubgroup V) (x : Vc) :
    x ∈ spanOver RC (b '' divLat c L) ↔ algebraMap Ω C c • x ∈ spanOver RC (b '' L) := by
  have hc' : algebraMap Ω C c ≠ 0 := by simpa using hc
  constructor
  · intro hx
    refine map_mem (algebraMap Ω C c • LinearMap.id) ?_ hx
    rintro _ ⟨v, hv, rfl⟩
    exact mem_span ⟨c • v, hv, by simp⟩
  · intro hx
    have := map_mem ((algebraMap Ω C c)⁻¹ • LinearMap.id) (S' := b '' divLat c L) ?_ hx
    · simpa only [LinearMap.smul_apply, LinearMap.id_apply, inv_smul_smul₀ hc'] using this
    rintro _ ⟨v, hv, rfl⟩
    refine mem_span ⟨c⁻¹ • v, ?_, by simp [← map_inv₀]⟩
    change c • c⁻¹ • v ∈ L
    rwa [smul_inv_smul₀ hc]
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
