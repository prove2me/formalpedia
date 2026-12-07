-- Prove2me | solution 1 for P2M_GlobalTheory_ThetaTri_mem_iSup_isLinAt_lin__10e6eececda9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:50.044502+00:00
-- url     : https://prove2.me/submissions/210782c4-d7ef-4347-83e7-ba8d5ea3e069

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_28.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemISupIsLinAtBilin
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_c9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacteristicFunctionIntegralApply
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_ThetaTri_single1_valAct1
import Theorems.hex_95.hex_d3.Thm_GlobalTheory_ThetaTri_eq_sum_single1
import Theorems.hex_1b.hex_f8.Thm_P2M_GlobalTheory_ThetaTri_map_mem_iSup_isLinAt__6e2d78edb059
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThetaTri
open MeasureTheory Formalism.IndefR.Datum GlobalTheory.ThetaLoc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n r : ℕ}
namespace GlobalTheory.ThetaTri
theorem _root_.solution {Θ B : Type} [AddCommGroup Θ] [Module ℂ Θ] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ B] (ω : GAf E n × GAf E r →* Module.End ℂ Θ) (P : Θ → Prop) (Q : (B →ₗ[ℂ] Θ) → Prop)
    (hQ : ∀ β f, P f → Q (single1 β f))
    (s : SplitPlace E) (μ η : (s.w.adicCompletion E)ˣ →* ℂˣ) (φ : B →ₗ[ℂ] Θ)
    (hφ : ∀ b, φ b ∈ ⨆ (ι : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin r) (s.w.adicCompletion E)) →ₗ[ℂ] Θ)
      (_ : IsLinAt ω s μ η ι ∧ ∀ Φ, P (ι Φ)), LinearMap.range ι) :
    φ ∈ ⨆ (ι : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin r) (s.w.adicCompletion E)) →ₗ[ℂ] (B →ₗ[ℂ] Θ))
      (_ : IsLinAt (valAct1 ω) s μ η ι ∧ ∀ Φ, Q (ι Φ)), LinearMap.range ι := by
  let bB := Module.finBasis ℂ B
  rw [eq_sum_single1 bB φ]
  refine Submodule.sum_mem _ fun l _ => ?_
  exact map_mem_iSup_isLinAt' ω (valAct1 ω) P Q (single1 (bB.coord l))
    (fun p f _ => single1_valAct1 ω _ p f) (fun f hf => hQ _ f hf) s μ η (hφ _)
end GlobalTheory.ThetaTri
