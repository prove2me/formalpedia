-- Prove2me | solution 1 for GlobalTheory.ConsGeo.card_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:50:32.603012+00:00
-- url     : https://prove2.me/submissions/7fe8e8a2-800a-44d4-8bda-3086f46d76eb

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumbersAgreeModel
import Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumberBaseChange
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFibreOpenProjective
import Definitions.hex_75.hex_74.Def_Development_AutomorphicArithmetic_DivisorFrames_PointsGenericFibreComponents
import Definitions.hex_05.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_FunctionFieldEssFiniteTypeInt
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicArithmetic_DivisorFrames_NonemptyLevelStructure
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelPointCount
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Definitions.hex_20.hex_c4.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingFlag
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
import Definitions.hex_ba.hex_26.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagMultiplicity
import Definitions.hex_1a.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagPrime
import Definitions.hex_21.hex_ad.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsSum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_c8.hex_94.Thm_UpperTheory_level_flag_multiplicity
import Theorems.hex_0a.hex_2e.Thm_UpperTheory_level_point_count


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Vert
open GlobalTheory GlobalTheory.ConsGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {O : Type} [CommRing O] {β : O →+* i₀.c.F} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β}
  {F : Type} [Field F] {e : F ≃+* i₀.c.F}
variable {σ : i₀.c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf (Xo i₀.l) i₀.c σ N}
namespace GlobalTheory.ConsGeo
theorem _root_.solution (h1 : 1 ≤ Dw.p + Dw.q) (z : admitted Y i₀) (L : Lev z.Z T) (C : FlagCpt T e) (q : Sp ℂ ⟶ C.Y.X)
    (hq : q ≫ C.π ≫ genStr T = spMap i₀.c.F.val.toRingHom) (hm : C.π (q (closedPoint ℂ)) ∈ Set.range T.jQ) :
    Nat.card {w : Sp ℂ ⟶ z.Z.X // Match L C w q} = cov z * embDeg (incl z.Z) := by
  have := T.jQ_open
  have hr : Set.range (q ≫ C.π) ⊆ Set.range T.jQ := by
    rintro _ ⟨w, rfl⟩
    rw [show w = closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact hm
  obtain ⟨y, hy⟩ : ∃ y, y ≫ T.jQ = q ≫ C.π := ⟨_, IsOpenImmersion.lift_fac T.jQ (q ≫ C.π) hr⟩
  obtain ⟨eq⟩ := UpperTheory.level_flag_multiplicity L C z.full q _ hy.symm
  rw [Nat.card_congr eq]
  exact UpperTheory.level_point_count L h1 ⟨y, by rw [← T.jQ_over, ← Category.assoc, hy, Category.assoc, hq]⟩
end GlobalTheory.ConsGeo
