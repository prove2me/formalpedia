-- Prove2me | solution 1 for GlobalTheory.FlatUnip.psiFlag_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:50.741194+00:00
-- url     : https://prove2.me/submissions/9a5c7db6-e384-48c2-af3c-435de1120784

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_MixModel_HypDec_levi_mem_NFlag
import Theorems.hex_58.hex_4a.Thm_GlobalTheory_MixPer_psiFlag_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FlatUnip
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
    {a b : GL (Fin ρ) (AE D)} (ha : a ∈ UX D ρ) (hb : b ∈ UX D ρ) {x y : k} (fa : psiFlag ψ d (d.levi a) = ψk x)
    (fb : psiFlag ψ d (d.levi b) = ψk (-y)) : psiFlag ψ d (d.levi (a * b⁻¹)) = ψk (x + y) := by
  have m := psiFlag_mul d ψ (d.levi_mem_NFlag (mul_mem ha (inv_mem hb) : a * b⁻¹ ∈ UX D ρ)) (d.levi_mem_NFlag hb)
  have hab : d.levi (a * b⁻¹) * d.levi b = d.levi a :=
    (d.levi.map_mul _ _).symm.trans (congrArg d.levi (inv_mul_cancel_right a b))
  rw [hab, fa, fb] at m
  refine mul_right_cancel₀ (Circle.coe_ne_zero _) (m.symm.trans ?_)
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel_right]
end GlobalTheory.FlatUnip
