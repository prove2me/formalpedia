-- Prove2me | solution 1 for UpperTheory.V.Two.towerFixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:14.716243+00:00
-- url     : https://prove2.me/submissions/dc4675d0-333a-4233-acba-1d238e0732d1

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevUAnti
import Definitions.hex_49.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevelRk
import Definitions.hex_06.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbExists
import Definitions.hex_b9.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbProps
import Definitions.hex_d2.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbField
import Definitions.hex_13.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_RkTransport
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GenOfRk
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CharStep
import Definitions.hex_cc.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_OrbTwo
import Definitions.hex_56.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneTwo
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QuadStep
import Definitions.hex_91.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_HasMuQ
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6f.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DegBasic
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LayerFn
import Definitions.hex_d9.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ShaTwo
import Definitions.hex_90.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IsAlgClosureRat
import Theorems.hex_2d.hex_0c.Thm_UpperTheory_V_Two_complex_of_root
import Theorems.hex_33.hex_e6.Thm_UpperTheory_V_Two_isAlgClosure_rat
import Theorems.hex_8f.hex_77.Thm_UpperTheory_V_Two_abRk
import Theorems.hex_10.hex_fe.Thm_UpperTheory_V_Two_genLE_of_abRk
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_07.hex_3c.Thm_UpperTheory_V_Two_CardLe_mono
import Theorems.hex_d6.hex_a5.Thm_UpperTheory_V_Two_XRk_mono
import Theorems.hex_50.hex_ce.Thm_UpperTheory_V_Two_hasMuQ
import Theorems.hex_a8.hex_5c.Thm_UpperTheory_V_Win_Good_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Two
namespace UpperTheory.V.Two
theorem _root_.solution (hFW : Published.FerreroWashington) (l : ℕ) [hl : Fact l.Prime] (h2 : l ≠ 2) (A : AbF) (hA : A.HasMu l) :
    ∃ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], IsAbField A L →
      Tower.GenLE ℤ_[l] (Tower.XX l L) R ∧ Tower.IsTower l L R := by
  have hμ : ∀ (L : Type) [Field L] [NumberField L], IsAbField A L → HasMuQ l L := fun L _ _ hL => by
    unfold HasMuQ
    rw [if_neg h2]
    exact hasMuQ.1 l A L hA hL
  obtain ⟨r, hr⟩ := abRk hFW l A hμ
  refine ⟨max 1 r, fun L _ _ hL => ?_⟩
  haveI := isAlgClosure_rat L (AlgebraicClosure L)
  have h := (hr (AlgebraicClosure L)).mono hl.out.pos (le_max_right 1 r)
  exact ⟨genLE_of_abRk 1 L hL h, complex_of_root (lt_of_le_of_ne hl.out.two_le h2.symm) (hasMuQ.1 l A L hA hL),
    hμ L hL, le_max_left _ _, genLE_of_abRk l L hL h⟩
end UpperTheory.V.Two
