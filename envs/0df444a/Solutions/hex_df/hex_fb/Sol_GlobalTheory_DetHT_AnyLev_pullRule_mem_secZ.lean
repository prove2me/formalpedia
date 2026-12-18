-- Prove2me | solution 1 for GlobalTheory.DetHT.AnyLev.pullRule_mem_secZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T06:46:46.178268+00:00
-- url     : https://prove2.me/submissions/52ad3e72-bc33-4f08-9b5b-76d293a3c5b8

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateConstantEverywhere
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringHypAnyLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_7f.hex_3c.Thm_GlobalTheory_ClassSumCompare_frUnder_unique
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_CovPull_below_exists
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_CovPull_frBor_down
import Theorems.hex_8d.hex_41.Thm_GlobalTheory_CovPull_pullRule_eq
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_FrameLift_frOver_map
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_59.hex_1e.Thm_GlobalTheory_SupLawProbe_evR_map
import Theorems.hex_ee.hex_8d.Thm_GlobalTheory_TransferCompare_allTest_framed
import Theorems.hex_73.hex_80.Thm_GlobalTheory_TransferCompare_evalWD_framed
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_TransferCompare_frBC_framed
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_evR_frBor_of_mem_secZ
import Theorems.hex_bf.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__GatR_isAdicComplete_e5d83f2ed8a2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.AnyLev
open GlobalTheory.CovPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
namespace GlobalTheory.DetHT.AnyLev
theorem _root_.solution (hO : GlobalTheory.ClsVal.Cmp.OverBase d) (hK : KA l ≤ KA d.l₂) {e : Ix Dw → ℤ}
    {f : Rul Xo c} (hf : f ∈ secZ Xo c e) : pullRule d f ∈ secZ d.Xo₂ d.c₂ e := by
  refine ⟨fun p q φ u u' hm => ?_, fun p t u u' hb => ?_⟩
  · letI := algDn d p.R
    letI := algDn d q.R
    obtain ⟨y, hy⟩ := below_exists d hO hK (S := p.R) (fun _ => rfl) u
    obtain ⟨y', hy'⟩ := below_exists d hO hK (S := q.R) (fun _ => rfl) u'
    let φc : p.R →ₐ[c.F] q.R := ⟨φ.toRingHom, fun a => φ.commutes (d.eF a)⟩
    obtain ⟨w, hw⟩ := GlobalTheory.TransferCompare.frBC_framed Xo c p.R q.R φc y
    have hw' : FrOver d u' w := GlobalTheory.FrameLift.frOver_map d (ψ := φc) (ψ₂ := φ) rfl hy hw hm
    obtain rfl : y' = w := GlobalTheory.ClassSumCompare.frUnder_unique d hy' hw'
    show pullRule d f q u' = φ (pullRule d f p u)
    rw [pullRule_eq d f q u' y' hy', pullRule_eq d f p u y hy]
    exact GlobalTheory.SupLawProbe.evR_map (GlobalTheory.TransferCompare.evalWD_framed Xo c) f hf.1 φc y
      (GlobalTheory.TransferCompare.allTest_framed Xo c p.R y) y' hw
  · letI := algDn d p.R
    obtain ⟨y, hy⟩ := below_exists d hO hK (S := p.R) (fun _ => rfl) u
    obtain ⟨y', hy'⟩ := below_exists d hO hK (S := p.R) (fun _ => rfl) u'
    show pullRule d f p u' = _ * pullRule d f p u
    rw [pullRule_eq d f p u' y' hy', pullRule_eq d f p u y hy]
    exact GlobalTheory.evR_frBor_of_mem_secZ GlobalTheory.abelianSchemeLaws_all.1.secBaseChange Xo c e hf p.R t y y' (frBor_down d hy hy' hb)
end GlobalTheory.DetHT.AnyLev
