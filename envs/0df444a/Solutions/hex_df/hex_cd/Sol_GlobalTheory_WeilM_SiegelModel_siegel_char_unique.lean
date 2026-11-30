-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.siegel_char_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:48:37.750789+00:00
-- url     : https://prove2.me/submissions/49c44c16-248e-4632-92c9-fcd015e2e211

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_37.hex_06.Thm_GlobalTheory_WeilM_SiegelModel_exists_levi
import Theorems.hex_ba.hex_cb.Thm_GlobalTheory_WeilM_SiegelModel_siegel_scalar_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [DecidableEq α]
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution {C : TestClass R} (hC : HasDiagForm C κ) {ψ : AddChar R ℂ} {ξ : E} (hq : IsQuad c ξ)
    {JA : Matrix α α E} {JB : Matrix Unit Unit E} {d : Darboux (symp c ξ JA JB) κ}
    {dd : Darboux (symp c ξ JA (dbl JB)) (κ ⊕ κ)} (h : IsDblCoord c ξ JA JB d dd) {χ χ' : Eˣ →* Circle}
    {om : UG c (dbl JB) →* Module.End ℂ ((κ ⊕ κ → R) → ℂ)}
    (h1 : SiegelRule c C ψ ξ JA (dbl JB) dd χ (diagCols Unit) om)
    (h2 : SiegelRule c C ψ ξ JA (dbl JB) dd χ' (diagCols Unit) om) : χ = χ' := by
  ext1 t
  obtain ⟨p, T, rfl, hp⟩ := exists_levi hq JB t
  exact siegel_scalar_unique hC h h1 h2 p T hp
end GlobalTheory.WeilM.SiegelModel
