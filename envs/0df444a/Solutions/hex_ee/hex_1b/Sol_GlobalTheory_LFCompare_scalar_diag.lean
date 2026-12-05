-- Prove2me | solution 1 for GlobalTheory.LFCompare.scalar_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:58.465163+00:00
-- url     : https://prove2.me/submissions/58217be0-a996-4b33-b868-d3c044e664fb

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_LFCompare_rhoVr_diag
import Theorems.hex_f1.hex_78.Thm_GlobalTheory_LFCompare_gaStar_pG_vac
import Theorems.hex_cd.hex_40.Thm_GlobalTheory_LFCompare_rhoM_coe
import Theorems.hex_4b.hex_0d.Thm_GlobalTheory_LFCompare_ne_zero_of_hwOK
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} {Dw : Datum H} {c : Coeff l}
  {a : (E →+* ℂ) × ℕ → ℕ} {Ix : Type} [Fintype Ix]
variable {lam : Ix → DomWeight n} {io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F} {hw : VVc c lam}
  {cga : Matrix (Fin n) (Fin n) E → c.F} {nab0 : Submodule (𝓞 c.F) (VVc c lam)}
namespace GlobalTheory.LFCompare
theorem _root_.solution (e : Ix ≃ Psi H) (ha : IsPartFam Dw a) (d : Psi H → ℤ) (hok : hwOK c lam hw)
    (h : IoLF (Dw := Dw) c a io (rhoM c (fun x => embF c (e x).1) lam) cga nab0 hw (pG (Dw := Dw) c a n))
    {t : Fin n → E} (ht : ∀ i, star (t i) * t i = 1) :
    cga (Matrix.diagonal t) = vacChar c n d (Matrix.diagonal t) *
      ∏ x, ∏ i, embF c (e x).1 (t i) ^ ((lamP Dw n ha d (e x)).w i - (lam x).w i) := by
  obtain ⟨hn, hinj, -, heq, -, -, hhw, -⟩ := h
  have hD := diag_unitary ht
  have e1 := heq _ hD hw
  rw [show rhoM c _ lam (Matrix.diagonal t) = _ from rhoM_coe _ lam (uGL _ hD), rhoVr_diag _ _ ht hw hok,
    map_smul io, hhw] at e1
  have e2 := gaStar_pG_vac Dw c ha hn d ht
  have e3 := congrArg (vacChar c n d (Matrix.diagonal t) • ·) e1
  rw [smul_comm _ (cga _), e2, smul_smul, smul_smul] at e3
  have hp : pG (Dw := Dw) c a n ≠ 0 := fun h0 =>
    ne_zero_of_hwOK hok (hinj (hhw.trans (h0.trans (map_zero io).symm)))
  have e4 := smul_left_injective c.F hp e3
  have h0 : ∀ (σ : E →+* c.F) i, σ (t i) ≠ 0 := fun σ i =>
    (_root_.map_ne_zero _).2 (right_ne_zero_of_mul_eq_one (ht i))
  rw [← e.prod_comp] at e4
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    zpow_ne_zero _ (h0 _ i)) (e4.symm.trans ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [embPsi, ← zpow_add₀ (h0 _ i)]
  congr 1
  ring
end GlobalTheory.LFCompare
