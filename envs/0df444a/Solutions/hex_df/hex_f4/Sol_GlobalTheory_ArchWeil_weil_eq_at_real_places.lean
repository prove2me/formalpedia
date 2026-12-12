-- Prove2me | solution 1 for GlobalTheory.ArchWeil.weil_eq_at_real_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:03:36.644257+00:00
-- url     : https://prove2.me/submissions/905277d5-7de8-4d9d-a064-4e7eec84ea57

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownRight
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_83.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorsEqAtRealPlacesSameExponents
import Theorems.hex_98.hex_e8.Thm_GlobalTheory_ArchWeil_det_ne_zero_of_hasSig
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_ArchWeil_det_ne_zero_of_map
import Theorems.hex_3b.hex_f1.Thm_GlobalTheory_ArchWeil_pair_eq_of_arch
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ArchWeil
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (Xa Xb : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) oa oa' ob ob',
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B Γ Xa oa oa' → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B Γ Xb ob ob' →
    (∀ g h, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ Γ.V (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) → h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ Γ.W (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) →
      ∀ Φ ∈ GlobalTheory.WeilM.schA F (Fin a × Fin (a + a')), oa (g, h) Φ = ob (g, h) Φ) ∧
    (∀ g h, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ Γ.V' (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) → h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ Γ.W (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) →
      ∀ Φ ∈ GlobalTheory.WeilM.schA F (Fin a' × Fin (a + a')), oa' (g, h) Φ = ob' (g, h) Φ) := by
  intro F E _ _ _ _ _ σ B a a' Γ Xa Xb oa oa' ob ob' ha hb
  have hσ := ha.base.cm
  have hψ := ha.base.std
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hVd : Γ.V.J.det ≠ 0 :=
    GlobalTheory.ArchWeil.det_ne_zero_of_map _ _ (GlobalTheory.ArchWeil.det_ne_zero_of_hasSig (ha.geo.hV.sig w))
  have hV'd : Γ.V'.J.det ≠ 0 :=
    GlobalTheory.ArchWeil.det_ne_zero_of_map _ _ (GlobalTheory.ArchWeil.det_ne_zero_of_hasSig (ha.geo.hV'.sig w))
  have hWd : Γ.W.J.det ≠ 0 := by
    refine GlobalTheory.ArchWeil.det_ne_zero_of_map _ (B.emb w).1 fun h0 => ?_
    have h1 := GlobalTheory.ArchWeil.det_ne_zero_of_hasSig (ha.geo.hW.sig w)
    rw [Matrix.det_smul, h0, mul_zero] at h1
    exact h1 rfl
  have eβ : ∀ z : (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E)ˣ, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) ((z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E) - 1) →
      Xb.β z = Xa.β z := fun z hz => Circle.ext (by rw [hb.chars.expβ z hz, ha.chars.expβ z hz])
  have eα : ∀ z : (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E)ˣ, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) ((z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E) - 1) →
      Xb.α z = Xa.α z := fun z hz => Circle.ext (by rw [hb.chars.expα z hz, ha.chars.expα z hz])
  refine ⟨GlobalTheory.ArchWeil.pair_eq_of_arch σ hσ Γ.V Γ.W Γ.M B.ψ hψ _ _ _ _ ha.geo.hV.herm hVd ha.geo.hW.skew hWd eβ
      (fun z hz => by rw [MonoidHom.div_apply, MonoidHom.div_apply, eβ z hz, eα z hz]) oa ob ha.weil hb.weil,
    GlobalTheory.ArchWeil.pair_eq_of_arch σ hσ Γ.V' Γ.W Γ.M' B.ψ hψ _ _ _ _ ha.geo.hV'.herm hV'd ha.geo.hW.skew hWd eα
      (fun z hz => by rw [MonoidHom.div_apply, MonoidHom.div_apply, eβ z hz, eα z hz]) oa' ob' ha.weil' hb.weil'⟩
end GlobalTheory.ArchWeil
