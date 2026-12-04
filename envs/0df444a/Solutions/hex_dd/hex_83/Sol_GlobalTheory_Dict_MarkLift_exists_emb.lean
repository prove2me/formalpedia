-- Prove2me | solution 1 for GlobalTheory.Dict.MarkLift.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:43:28.18547+00:00
-- url     : https://prove2.me/submissions/44148615-f8e1-469d-87dd-5977c018bd66

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_bar
import Theorems.hex_c8.hex_e6.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_half
import Theorems.hex_df.hex_7f.Thm_GlobalTheory_Dict_MarkLift_mem_mults
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}
namespace GlobalTheory.Dict.MarkLift
theorem _root_.solution {l : Geo.Tor.Level H} {L : Lt E r} {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (h : IsMark l L mk)
    {u v : 𝓞 E} (hu : u ∈ l.Mb) (hv : v ∈ Mfr l) (huv : u + v = 1) :
    ∃ φ : LaMod Dw l →ₗ[𝓞 E] ((Fin r → E) ⧸ mults l.M L), Function.Injective φ ∧
      LinearMap.range φ = (Mfr l • L).map (mults l.M L).mkQ ∧
      ∀ a, φ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (mk (v • a)) := by
  let ψ : Dw.La →ₗ[𝓞 E] ((Fin r → E) ⧸ mults l.M L) := (mults l.M L).mkQ ∘ₗ mk ∘ₗ (v • LinearMap.id)
  have hψ : ∀ a, ψ a = Submodule.Quotient.mk (mk (v • a)) := fun _ => rfl
  have hker : LinearMap.ker ψ = l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := by
    ext a
    rw [LinearMap.mem_ker, hψ, Submodule.Quotient.mk_eq_zero, mem_mults]
    constructor
    · intro h1
      have h2 := LevelFibre.mem_of_modN l (h.inj _ (Submodule.smul_mem_smul hv trivial) h1)
      have : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul hu trivial) h2
    · intro h1
      obtain ⟨b, hb⟩ := modN_of_mem_bar l hv h1
      exact ⟨mk b, h.mem b, by rw [hb, map_nsmul]⟩
  refine ⟨Submodule.liftQ _ ψ hker.ge, ?_, ?_, fun a => hψ a⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  · rw [Submodule.range_liftQ]
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨mk (v • a), by rw [map_smul]; exact Submodule.smul_mem_smul hv (h.mem a), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, t, ht, rfl⟩ := h.surj w hw
      obtain ⟨b, -, hb⟩ := modN_of_mem_half l hu ha
      refine ⟨a, (Submodule.Quotient.eq _).2 (mem_mults.2 ⟨-(mk b + t), L.neg_mem (L.add_mem (h.mem b) ht), ?_⟩)⟩
      have : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
      have e : mk a = l.M • mk b + mk (v • a) := by rw [← map_nsmul, ← hb, ← map_add, ← this]
      show mk (v • a) - (mk a + l.M • t) = _
      rw [e, smul_neg, smul_add]
      abel
end GlobalTheory.Dict.MarkLift
