-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.af_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:52.121504+00:00
-- url     : https://prove2.me/submissions/0928653b-8cc9-4215-aedd-91a496c1b63c

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_3a.hex_55.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_linMap_single
import Theorems.hex_5e.hex_b1.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_af

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution [One F] (χ : F → Ω) (h0 : χ 0 = 0) (h1 : χ 1 = 1)
    (hS : Summand (D.l1 R p) (LinearMap.range (linMap n χ))) :
    ∃ π : ((Fin n → F) → Ω) →ₗ[Ω] (Fin n → Ω), (∀ w, π (linMap n χ w) = w) ∧
      ∀ v ∈ D.l1 R p, π v ∈ D.af R p χ := by
  obtain ⟨ρ, a1, a2, a3⟩ := hS
  let ev : ((Fin n → F) → Ω) →ₗ[Ω] (Fin n → Ω) :=
    LinearMap.pi fun j => LinearMap.proj (Pi.single j (1 : F) : Fin n → F)
  have hev : ∀ w, ev (linMap n χ w) = w := fun w => by
    funext j
    exact linMap_single χ h0 h1 w j
  refine ⟨ev ∘ₗ ρ, fun w => ?_, fun v hv => ?_⟩
  · rw [LinearMap.comp_apply, a2 _ ⟨w, rfl⟩, hev]
  · obtain ⟨w, hw⟩ := a1 v
    rw [mem_af, LinearMap.comp_apply, ← hw, hev, hw]
    exact a3 v hv
end PositivityTheory.Xgn.GoodLatticeBaseChange
