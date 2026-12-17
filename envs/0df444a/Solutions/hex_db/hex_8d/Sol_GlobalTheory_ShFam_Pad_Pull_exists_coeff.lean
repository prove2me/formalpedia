-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.Pull.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:37:15.876511+00:00
-- url     : https://prove2.me/submissions/93f3190d-2c45-4d01-a020-8d9f6a2a1965

import Mathlib
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrNormPush
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPointsStatement
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValuesStatement
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTangentOfUniqueIntegralLiftStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentFamilyOfUniqueLiftPrimeStatement
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUniqueStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_ShFam_Pad_Pull_frame_ind
import Theorems.hex_52.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_chart_frame
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_ShFam_Pad_Pull_push_frame
import Theorems.hex_e0.hex_77.Thm_GlobalTheory_ShFam_Pad_Pull_push_tri
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_25.hex_af.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_diag
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
open GlobalTheory.LieMet MonObj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z Z' : Mdl Y i₀} {f : Z'.X ⟶ Z.X} {τ : (Y Z'.i).X ⟶ (Y Z.i).X}
  {b : Bool} {st : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Letter Dw}
variable (hf : IsMap Z' Z f) {mu : SABMap (Y Z'.i).t (Y Z.i).t τ} (hT : IsTrans Z.i Z'.i τ mu)
  (hty : ∀ τ n, n ≤ Dw.mult τ → n ∈ Z.ty τ) (M : LineModel Z b st x)
include hf hT hty
namespace GlobalTheory.ShFam.Pad.Pull
theorem _root_.solution {k : Type} [Field k] {w : Sp k ⟶ Z'.X} {a' : Fin Z'.m} {φ' : Γ(Z'.X, (Z'.U a').1) →+* k}
    (h' : spMap φ' ≫ Z'.chart a' = w) {a : Fin Z.m} {φ : Γ(Z.X, (Z.U a).1) →+* k} (h : spMap φ ≫ Z.chart a = w ≫ f) :
    ∃ cf : Fin (Dw.mult x.1) → k, cf x.2 ≠ 0 ∧
      IsCombAtG (Y Z.i).t ((w ≫ f) ≫ Z.π) ((Z.fr a).bc φ x.1) cf ((Z'.fr a').bc φ' x.1 x.2 ≫ mu.φ) := by
  obtain ⟨cf, -, hc⟩ := push_tri hf hT hty h' h x.1 x.2
  exact ⟨cf, ((push_tri hf hT hty h' h x.1).diag (frame_ind (chart_frame Z h) _) (frame_ind (push_frame hf hT h' h) _)
    hc).1, hc⟩
end GlobalTheory.ShFam.Pad.Pull
