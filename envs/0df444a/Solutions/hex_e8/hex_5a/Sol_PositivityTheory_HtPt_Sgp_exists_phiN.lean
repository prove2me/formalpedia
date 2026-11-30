-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.exists_phiN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:01.171482+00:00
-- url     : https://prove2.me/submissions/bca15643-d2ef-4ef1-ba59-b6e9e33139a7

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_50.hex_b7.Thm_PositivityTheory_HtPt_Sgp_co_surj
import Theorems.hex_37.hex_fa.Thm_PositivityTheory_HtPt_Sgp_mkN_surj
import Theorems.hex_7c.hex_c9.Thm_PositivityTheory_HtPt_Sgp_ker_co
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (E : Type) [Field E] [NumberField E] (n p : ℕ) :
    ∃ φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p, ∀ x, φ (co p x) = mkN p x := by
  let e1 := QuotientAddGroup.quotientKerEquivOfSurjective _ (co_surj (E := E) (n := n) p)
  let e2 := QuotientAddGroup.quotientAddEquivOfEq (ker_co (E := E) (n := n) p)
  let e3 := QuotientAddGroup.quotientKerEquivOfSurjective (mkH (E := E) (n := n) p) (mkN_surj p)
  refine ⟨e1.symm.trans (e2.trans e3), fun x => ?_⟩
  have h1 : e1.symm (co p x) = (x : (Fin n → 𝓞 E) ⧸ (co (E := E) (n := n) p).ker) := by
    rw [AddEquiv.symm_apply_eq]; rfl
  simp only [AddEquiv.trans_apply, h1]
  rfl
end PositivityTheory.HtPt.Sgp
