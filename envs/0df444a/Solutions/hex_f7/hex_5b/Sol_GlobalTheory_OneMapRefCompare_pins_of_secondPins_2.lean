-- Prove2me | solution 2 for GlobalTheory.OneMapRefCompare.pins_of_secondPins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:00:41.60443+00:00
-- url     : https://prove2.me/submissions/cbb86ca7-ce6d-4043-8d5e-1b45aaa9f324

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_71.hex_6b.Thm_GlobalTheory_OneMapRefCompare_exists_cover_dict
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_88.hex_0e.Thm_Formalism_IndefR_FWT_embV_eq_embF
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_LevelEquivCompare_actLaws_congr
import Theorems.hex_94.hex_22.Thm_GlobalTheory_OneMapAll_thAdIs_thAdOf
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_89.hex_fd.Thm_GlobalTheory_TwistFactorCompare_eq_one_of_chrEq_one
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  {c' : Coeff T.Q.l} (hle : T.Q.c.F ≤ c'.F) (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i) (jL : D.what₂.LL →+* c'.F)
  (lev : G → ((T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La) ×
    ((T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La))
  (c0' : VsV D i c'.F →ₛₗ[c'.F.val.toRingHom] (R.cV i).W)
  (io : VsV D i c'.F →ₗ[c'.F] MvPolynomial (LtN (T.Q.Dw ((i : ℕ) + 1)) (Vc D i).rank) c'.F)
  (dδ : DeltaDat (T.Q.Xo ((i : ℕ) + 1)) c' (Vc D i).rank) {Cl : Type} [Fintype Cl] (h : Cl → GA D (Vc D i))
  (La : Cl → GenLat D.host.E (Vc D i).rank) (Nc gam : Cl → ℕ) (vol : c'.F) (ep : Cl → c'.F)
  (w : Cl → (Fin (Vc D i).rank → LevQ (T.Q.Dw ((i : ℕ) + 1)) dδ.l₂) → c'.F) (v₀ : (R.MW i (sg0 D A)).Vec)
variable (κ : WeightFamilies.Wt D ((i : ℕ) + 1))
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution {F : Face D A} (hT : LawsJ T) (hC : R.Char F) (h1 : LiftPins T R i (wtA κ) v₀ lev c0' io jL)
    (h2 : CoverPins T R i dδ) (h3 : ClassPins T R i c0' dδ h La Nc gam vol ep w) :
    ∃ X : Extra (Cl := Cl) dδ, Reads (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w v₀ X) v₀ h ∧
      (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w v₀ X).Pins κ v₀ (iotaW T i) (T.x₀ ((i : ℕ) + 1) (sigB T hle)) := by
  obtain ⟨a1, a2, a3, hw, a4⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  obtain ⟨bad, J', Lh, B, epF, φ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h3
  obtain ⟨U₂, dict₂, d1, d2⟩ := exists_cover_dict T i hle hV hT dδ (b1 ()).2.1 b3
  have hA : T.Q.l.A = 1 := hT.pins.2.1.2
  have e : embV D jL = fun τ => embF c' (tauE D τ) := funext fun τ => embV_eq_embF c' jL a1.field τ
  have hth := GlobalTheory.OneMapAll.thAdIs_thAdOf R i A.μ0 h c0' hC.models.HV c2.2.2.1 c2.2.2.2.2.2.1 v₀
  have e' := fun c : Coeff T.Q.l => GlobalTheory.LevelEquivCompare.actLaws_congr (Xo := T.Q.Xo ((i : ℕ) + 1)) (c := c) (lev := lev)
    (lev' := fun g => ((lev g).1, LinearMap.id)) hA fun _ => rfl
  rw [e] at a4
  refine ⟨⟨bad, Lh, B, epF, φ, hw, U₂, dict₂⟩, ⟨hth, fun _ => Iff.rfl⟩, a1,
    fun _ => ⟨⟨h, J', c2, c5, hth, fun _ => Iff.rfl⟩, c6, fun g x _ => ?_, c9, b2⟩,
    ⟨(e' _).1 a2, (e' _).1 a3⟩,
    fun _ => ⟨Nat.pos_of_ne_zero c2.1, c1⟩, fun _ => ⟨c3, c4⟩, fun _ => ⟨c8, c7⟩, a4, c10, b1, d1, fun _ => d2⟩
  rw [GlobalTheory.TwistFactorCompare.eq_one_of_chrEq_one (hC.lev.xi_base ▸ hC.lev.xi A.μ0) x]
  rfl
end GlobalTheory.OneMapRefCompare
