-- Prove2me | solution 1 for GlobalTheory.LFCompare.scalar_eq_vacChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:05.237028+00:00
-- url     : https://prove2.me/submissions/65905018-4573-4352-9985-e1b575ffb010

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_fc.hex_57.Thm_GlobalTheory_LFCompare_exists_lift
import Theorems.hex_94.hex_8a.Thm_GlobalTheory_LFCompare_gaStar_mem
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_LFCompare_letRep_unitary
import Theorems.hex_4b.hex_0d.Thm_GlobalTheory_LFCompare_ne_zero_of_hwOK
import Theorems.hex_de.hex_bf.Thm_GlobalTheory_LFCompare_rhoVr_mem
import Theorems.hex_ee.hex_1b.Thm_GlobalTheory_LFCompare_scalar_diag
import Theorems.hex_29.hex_a0.Thm_GlobalTheory_LFCompare_scalar_eq_of_diag
import Theorems.hex_5f.hex_c0.Thm_GlobalTheory_LFCompare_vacChar_congr
import Theorems.hex_2f.hex_97.Thm_GlobalTheory_LFCompare_vacChar_mem
import Theorems.hex_68.hex_e3.Thm_GlobalTheory_LFCompare_vacChar_mul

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
theorem solution (e : Ix ≃ Psi H) (ha : IsPartFam Dw a) (d : Psi H → ℤ)
    (hl : lam = fun x => lamP Dw n ha d (e x)) (hok : hwOK c lam hw)
    (h : IoLF (Dw := Dw) c a io (rhoM c (fun x => embF c (e x).1) lam) cga nab0 hw (pG (Dw := Dw) c a n))
    (γ : Matrix (Fin n) (Fin n) E) (hγ : γᴴ * γ = 1) : cga γ = vacChar c n d γ := by
  obtain ⟨φ, hφ, hsm⟩ := exists_lift h
  haveI : Module.Finite c.F (VVc c lam) := Module.Finite.of_basis (bVV c.F lam)
  refine scalar_eq_of_diag (rhoVr (fun x => embF c (e x).1) lam) φ _ (ne_zero_of_hwOK hok) cga _
    hsm (fun t ht => ?_) (fun _ _ => vacChar_congr c d) (vacChar_mul c d) (by simp [vacChar])
    (fun Γ hΓ hr => ⟨vacChar_mem c d Γ hΓ hr, fun ℓ => ⟨rhoVr_mem _ _ Γ hΓ hr _ ℓ, ?_⟩⟩) γ hγ
  · rw [scalar_diag e ha d hok h ht, hl]
    simp
  · obtain ⟨r, hr'⟩ := io.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.2.1)
    convert gaStar_mem Dw c Γ hr (io hw) (ℓ ∘ₗ r) using 2 with s
    rw [← letRep_unitary Dw c _ (hΓ s), ← hφ, LinearMap.comp_apply, ← LinearMap.comp_apply r, hr', LinearMap.id_apply]
