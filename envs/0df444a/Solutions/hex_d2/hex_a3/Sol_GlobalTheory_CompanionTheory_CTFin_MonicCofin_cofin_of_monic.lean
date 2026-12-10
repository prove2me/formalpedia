-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.MonicCofin.cofin_of_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T05:44:21.723711+00:00
-- url     : https://prove2.me/submissions/0b194f91-cccd-4416-860c-46298e2ce35b

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_a9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
import Theorems.hex_db.hex_de.Thm_GlobalTheory_CompanionTheory_CTFin_MonicCofin_cofin_of_algHom
import Theorems.hex_69.hex_a1.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_range_val
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.MonicCofin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.MonicCofin
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ)
    (J : Set (Module.End ℂ (Sm E n))) (hJ : J ⊆ Zalg E n)
    (hq : ∀ (τ : E →+* ℂ) (u : ℂ), ∃ q : Polynomial ℂ, q.Monic ∧ Polynomial.aeval (cap (a := n) τ u) q ∈ J) :
    Cofin J := by
  have hcomm : ∀ x ∈ {z : Module.End ℂ (Sm E n) | ∃ (τ : E →+* ℂ) (u : ℂ), z = cap (a := n) τ u},
      ∀ y ∈ {z : Module.End ℂ (Sm E n) | ∃ (τ : E →+* ℂ) (u : ℂ), z = cap (a := n) τ u}, x * y = y * x :=
    fun x hx y hy => (GlobalTheory.AutGrowth.KilledFin.Zalg_commute (Algebra.subset_adjoin hx) (Algebra.subset_adjoin hy)).eq
  exact @cofin_of_algHom E _ _ _ n (Zalg E n) (Algebra.adjoinCommRingOfComm ℂ hcomm) (Subalgebra.algebra _)
    (Zalg E n).val Subtype.val_injective (Subalgebra.range_val _) J hJ hq
end GlobalTheory.CompanionTheory.CTFin.MonicCofin
