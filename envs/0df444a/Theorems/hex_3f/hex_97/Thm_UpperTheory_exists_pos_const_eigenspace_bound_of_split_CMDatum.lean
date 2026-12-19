-- Prove2me | Theorems.hex_3f.hex_97.Thm_UpperTheory_exists_pos_const_eigenspace_bound_of_split_CMDatum
-- name    : UpperTheory.exists_pos_const_eigenspace_bound_of_split_CMDatum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:35:00.651025+00:00
-- url     : https://prove2.me/theorems/3f977c36-1a94-5182-a360-605334a24f7c
-- title:
--   Upper Theory: exists pos const eigenspace bound of split CMDatum
-- statement:
--   The Upper Theory construction uses the exists pos const eigenspace bound of split CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsPosConstEigenspaceBoundOfSplitCMDatum.lean#L469-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsPosConstEigenspaceBoundOfSplitCMDatum.lean#L469-L663

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
import Definitions.hex_56.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensEProd
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_ca.hex_d4.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsBoundDimSimultaneousLocalEigenspaceOfOpenC
import Definitions.hex_7e.hex_cf.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsPosConstEigenspaceBoundOfSplitCMDatum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
open UpperTheory.EigenspaceProjectionTraces

theorem UpperTheory.exists_pos_const_eigenspace_bound_of_split_CMDatum :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n →
        ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (νE : Measure (archGroup E n)) [νE.IsHaarMeasure] (aE : TI E n)
          (q : Pl F) (w₀ : PlacesOver E q), GM.Split E q → ∀ T : Ty σ n q w₀,
          (∀ v ∈ nsS T, ∀ u : PlacesOver E v, u = T.mk' v) →
          ∃ κ : ℝ, 0 < κ ∧ ∀ (L : GM.Loc σ n q w₀) (ψ : ∀ v : Pl F, Gw n (T.mk' v).1 → ℂ), FitsV T L ψ →
          ∀ (r₁ : ℕ) (p₁ : Fin r₁ → Pl F), Function.Injective p₁ → (∀ v, v ∈ T.sp ↔ v ∈ Set.range p₁) →
          ∀ (r₂ : ℕ) (p₂ : Fin r₂ → Pl F), Function.Injective p₂ → (∀ v, v ∈ nsS T ↔ v ∈ Set.range p₂) →
          ∀ [∀ u : Pl E, MeasurableSpace (Gw n u)] [∀ u : Pl E, BorelSpace (Gw n u)] (mm : ∀ u : Pl E, Measure (Gw n u)),
            (∀ u, (mm u).IsHaarMeasure ∧ mm u (T.J u) = 1) →
          ∀ (B₁ : Fin r₁ → LL μ →L[ℂ] LL μ) (B₂ : Fin r₂ → LL μ →L[ℂ] LL μ),
            (∀ i, IsOloc μ (T.mk' (p₁ i)).1 (mm _) (ψ (p₁ i)) (B₁ i)) → (∀ i, IsOloc μ (T.mk' (p₂ i)).1 (mm _) (ψ (p₂ i)) (B₂ i)) →
          ∀ g : TG E n, (∀ x, g x = avg (tensE (GM.onInf aE) L.φ) x) →
            Rop μ g = (κ : ℂ) • (Oinf μ νE aE ∘L (List.ofFn B₁).prod ∘L (List.ofFn B₂).prod ∘L prj (offN μ T)) := by sorry
