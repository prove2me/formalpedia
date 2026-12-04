-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.tTool2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:13:22.734596+00:00
-- url     : https://prove2.me/submissions/e0b194b2-3a7d-4eb8-b07f-670d305a5f43

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_fp_pull
import Theorems.hex_4f.hex_40.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_b1
import Theorems.hex_87.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_gamma_sub_of_frobenius_power
import Theorems.hex_49.hex_d0.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_uniq_alt_alt
import Theorems.hex_34.hex_b7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_linear_of_frobenius_power
import Theorems.hex_e2.hex_ce.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hermFlagUnipotent_anisotropic_vector_sub_mem
import Theorems.hex_54.hex_82.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_uniformizer_dvd_of_frobenius_power
import Theorems.hex_41.hex_85.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rs_ex
import Theorems.hex_8b.hex_ee.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_trunc_ex
import Theorems.hex_43.hex_35.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_span_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satPCore_of
import Theorems.hex_83.hex_e1.Thm_UpperTheory_Reformulated_B_IntegerSpanGenerators_span_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [NeZero n] [IsDomain O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W := by
  intro hA hl j M X σ hc
  have hj : 1 ≤ j := by rcases hc with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> omega
  have hM : 1 ≤ M := by rcases hc with ⟨-, hM, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W :=
    Formalism.MainNotions.UnusedSlot80.SatPW.satPCore_of W hinj (fun T hT => h9 T hT)
  have h2 := (hTr hA).2.1
  refine ⟨fun T hT i => ?_, ?_⟩
  · have h9r := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).1
    have hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W := Formalism.MainNotions.LiftingTheory.lifta_ring_of W h9r
    obtain ⟨r, s, hrs⟩ := rs_ex W hTr hlm h9r hA hl hc
    refine ⟨fun w hw => trunc_ex W hinj hO2 h9 hH hTr hlm hA hl hc T hT i w hw,
      fun w z hw hz => ⟨b1 W T i hz, fp_pull W T i j _ (gamma_sub_of_frobenius_power W hR hsp hA h2 T hT i hj hw hz)⟩,
      fun w z z' _ hz hz' => fp_pull W T i j _ (uniq_alt_alt W hinj hO2 h9 hH hR hsp hA h2 T hT i hj hz hz'),
      fun a a' w w' z z' z'' _ _ hz hz' hz'' =>
        fp_pull W T i j _ (linear_of_frobenius_power W hinj hO2 h9 hH hR hsp hA h2 T hT i hj a a' hz hz' hz''),
      fun w z hw hw1 hz => fp_pull W T i j _ (uniformizer_dvd_of_frobenius_power W hinj hO2 h9 hH hR hsp hA h2 T hT i hj hM hw hw1 hz),
      span_gen W hinj hO2 h9 hH hR hsp hA h2 T hT i hj r s hrs⟩
  · intro T T' F hT hT' i w z z' _ hz hz'
    have hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W := Formalism.MainNotions.LiftingTheory.lifta_ring_of W (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).1
    exact fp_pull W T' i j _ (hermFlagUnipotent_anisotropic_vector_sub_mem W hinj hO2 h9 hH hR hsp hA h2 F hT hT' i hj hz hz')
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
