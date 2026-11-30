-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:56.449221+00:00
-- url     : https://prove2.me/submissions/f3f4c652-769d-4bfa-af3f-5568a785a8c4

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Theorems.hex_53.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_ht_surjective
import Theorems.hex_6d.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_T_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
namespace GlobalTheory.CompanionTheory.Ar.HT.PtBasic
theorem _root_.solution : P.om'.IsLattice C := by
  have hT := T_lattice P
  refine ⟨?_, ?_⟩
  · rw [HTPoint.om']
    exact hT.fg.map _
  · rw [HTPoint.om', Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span,
      hT.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact ht_surjective P
end GlobalTheory.CompanionTheory.Ar.HT.PtBasic
