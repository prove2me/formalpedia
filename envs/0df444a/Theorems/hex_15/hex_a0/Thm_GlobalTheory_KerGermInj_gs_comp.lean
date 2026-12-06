-- Prove2me | Theorems.hex_15.hex_a0.Thm_GlobalTheory_KerGermInj_gs_comp
-- name    : GlobalTheory.KerGermInj.gs_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:10.680493+00:00
-- url     : https://prove2.me/theorems/15a07e05-50cf-5256-9094-b5c9e69b8474
-- title:
--   Ker Germ Inj: gs comp
-- statement:
--   The Ker Germ Inj construction uses the gs comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDifferentialKernelZeroGerms.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDifferentialKernelZeroGerms.lean#L20-L23

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_69.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLineBundleSectionsProjectiveOverDvr
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDifferentialKernelZeroGerms
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_MulSplit_gs_comp
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_SecRingIso_gs_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.KerGermInj
open GlobalTheory.AbLaw

theorem GlobalTheory.KerGermInj.gs_comp {Y Z X : Scheme.{0}} (f : Z ⟶ Y) (h : Y ⟶ X) (z : Z) (U : X.Opens) (hU : h (f z) ∈ U)
    (a : Γ(X, U)) : gs (f ≫ h) z U a = (f.stalkMap z).hom (gs h (f z) U a) := by sorry
