-- Prove2me | solution 1 for GlobalTheory.DefPt.ReadsPt.exists_linearMap_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:31.067882+00:00
-- url     : https://prove2.me/submissions/d8e0aad0-1d19-4255-b76c-ed479b6e847f

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_62.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdemAtEqOneIff
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_46.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalAtMulTriangularIntVec
import Definitions.hex_21.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTvalInvertible
import Definitions.hex_47.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLawStatement
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFrameRingOverTestRing
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FramePolynomialEquivariantAndNeZero
import Definitions.hex_34.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqProdBlockDetPolyPowMul
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_c4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PoincarePointwiseStatement
import Definitions.hex_e2.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPo
import Theorems.hex_c0.hex_5b.Thm_GlobalTheory_DefPt_ReadsPt_eq_of_reads
import Theorems.hex_90.hex_3d.Thm_GlobalTheory_DefPt_ReadsPt_exists_reads
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_DefPt_ReadsPt_exists_coord
import Theorems.hex_c3.hex_da.Thm_GlobalTheory_DefPt_ReadsPt_reads_add
import Theorems.hex_06.hex_af.Thm_GlobalTheory_DefPt_ReadsPt_reads_smul
import Theorems.hex_ca.hex_92.Thm_GlobalTheory_DefPt_ReadsPt_eq_zero_of_reads
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_DefPt_ReadsPt_mem_cusp_of_sec
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b0.hex_6a.Thm_GlobalTheory_AllWt_cuspW_wtZ
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_EquivDesc_exists_coord
import Theorems.hex_98.hex_30.Thm_GlobalTheory_Ex_FibIso_exists_reads
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Ex_StepInh_exists_coord
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_OneBasis_UnitTerm_exists_coord
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_PELPeriod_exists_coord
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_SectionsDescent_exists_coord
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_ZJ_Core_exists_coord
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.ReadsPt
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Frames GlobalTheory.FlatLine.Definite
open scoped Matrix Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {Z : Comp Xo c} {y₀ : FrPt Xo c c.F}
namespace GlobalTheory.DefPt.ReadsPt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (ξ : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), DefCase U ξ → Dom a n → ∀ (Z : Comp Xo c) (P : PtData Z), ∃ φ : (TIdx (part Dw a) → c.F) →ₗ[c.F] Rul Xo c, Function.Injective φ ∧ LinearMap.range φ = cuspOn U Z (wtZ a n) ∧ ∀ x, Reads Z P.y₀ a n x (φ x) := by
  intro E _ _ _ H Dw l Xo c r U ξ a n hD hd Z P
  choose F hF hR using fun x : TIdx (part Dw a) → c.F => exists_reads (n := n) P.on P.only x
  let φ : (TIdx (part Dw a) → c.F) →ₗ[c.F] Rul Xo c :=
    { toFun := F
      map_add' := fun x x' => eq_of_reads P.only (hF _) (add_mem (hF x) (hF x')) (hR _) (reads_add (hR x) (hR x'))
      map_smul' := fun b x =>
        eq_of_reads P.only (hF _) (Submodule.smul_mem _ b (hF x)) (hR _) (reads_smul b (hR x)) }
  refine ⟨φ, (injective_iff_map_eq_zero φ).2 fun x hx => eq_zero_of_reads (n := n) ((show F x = 0 from hx) ▸ hR x), ?_, hR⟩
  ext f
  rw [cuspOn, cuspW_wtZ]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_cusp_of_sec hD.q hD.unf hd (hF x), (hR x).1⟩
  · rintro ⟨h1, h2⟩
    have hf := cusp_le_sec Xo c U a n h1
    obtain ⟨x, hx⟩ := exists_coord (y₀ := P.y₀) hf h2
    exact ⟨x, eq_of_reads P.only (hF x) hf (hR x) hx⟩
end GlobalTheory.DefPt.ReadsPt
