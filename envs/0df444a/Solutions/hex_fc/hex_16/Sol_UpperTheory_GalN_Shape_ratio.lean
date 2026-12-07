-- Prove2me | solution 1 for UpperTheory.GalN.Shape.ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:46:34.005084+00:00
-- url     : https://prove2.me/submissions/727354cf-9119-46b0-b23d-2adef5b430e3

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_37.hex_4f.Thm_UpperTheory_GalN_Shape_mem_window
import Theorems.hex_3a.hex_23.Thm_UpperTheory_GalN_window_ratio
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_6f.hex_b3.Thm_GlobalTheory_RowTie_EigTwist_eig_lpTw
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_WeilDeligne_WD_monomial_twist_iff
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_WeilDeligne_norm_qPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
namespace Shape
theorem _root_.solution {y : WD h} {c : ℝ} (hy : Shape (y.lpTw c)) (hm : y.mono0) {φ : Weil h} (hφ : deg φ = 1)
    {α β : ℂ} (hα : α ∈ y.eig φ) (hβ : β ∈ y.eig φ) : ‖α‖ < ((normV w : ℕ) : ℝ) * ‖β‖ := by
  have k : ∀ γ ∈ y.eig φ, ‖γ‖ * ((normV w : ℕ) : ℝ) ^ c ∈ window w := fun γ hγ => by
    rw [← norm_qPow, ← norm_mul]
    refine hy.mem_window ((WD.monomial_twist_iff _ _).2 hm) hφ ?_
    rw [GlobalTheory.RowTie.EigTwist.eig_lpTw _ hφ]
    exact Multiset.mem_map_of_mem _ hγ
  have hq : (0 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast zero_lt_one.trans (one_lt_normV w)
  have := window_ratio (k α hα) (k β hβ)
  rw [← mul_assoc] at this
  exact lt_of_mul_lt_mul_right this (Real.rpow_nonneg hq.le _)
end Shape
end UpperTheory.GalN
