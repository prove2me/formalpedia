-- Prove2me | Theorems.hex_05.hex_3e.Thm_GlobalTheory_ThetaTri_mem_iSup_isLinAt_omSub
-- name    : GlobalTheory.ThetaTri.mem_iSup_isLinAt_omSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:53.224508+00:00
-- url     : https://prove2.me/theorems/053e7d10-49ba-50ae-a811-b3e7596d3b9f
-- title:
--   Theta Tri: mem i Sup is Lin At om Sub
-- statement:
--   The Theta Tri construction uses the mem i Sup is Lin At om Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacteristicFunctionIntegralApply.lean#L411-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacteristicFunctionIntegralApply.lean#L411-L437

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_28.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemISupIsLinAtBilin
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_c9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacteristicFunctionIntegralApply
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
variable {D : D7} {V W : Formalism.BasicNotions.TH.HSp D}
  (om : Formalism.L2.Theta.GA D V × Formalism.L2.Theta.GA D W →* Module.End ℂ (WO V W → ℂ))
  {TauV Fm C : Type} [AddCommGroup TauV] [Module ℂ TauV]
  [AddCommGroup Fm] [Module ℂ Fm] [AddCommGroup C] [Module ℂ C]
  (fV : Fm →ₗ[ℂ] (Formalism.L2.Theta.GA D V → TauV)) (yv : C →ₗ[ℂ] (Formalism.L2.Theta.GA D W → ℂ))
  (νV : Measure (Formalism.L2.Theta.GA D V)) (𝓕V : Set (Formalism.L2.Theta.GA D V)) (νW : Measure (Formalism.L2.Theta.GA D W))
  (𝓕W : Set (Formalism.L2.Theta.GA D W)) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF D.host.F) ℂ)
  (ω : GAf E n × GAf E r →* Module.End ℂ (WO V W → ℂ))

theorem GlobalTheory.ThetaTri.mem_iSup_isLinAt_omSub (s : SplitPlace E) (μ η : (s.w.adicCompletion E)ˣ →* ℂˣ)
    {φ : TauV →ₗ[ℂ] (WO V W → ℂ)} (hφS : φ ∈ OmSub om fV yv νV 𝓕V νW 𝓕W ψ ω)
    (hφ : φ ∈ ⨆ (ι : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin r) (s.w.adicCompletion E)) →ₗ[ℂ] (TauV →ₗ[ℂ] (WO V W → ℂ)))
      (_ : IsLinAt (valAct1 ω) s μ η ι ∧ ∀ Φ, ι Φ ∈ OmSub om fV yv νV 𝓕V νW 𝓕W ψ ω), LinearMap.range ι) :
    (⟨φ, hφS⟩ : ↥(OmSub om fV yv νV 𝓕V νW 𝓕W ψ ω)) ∈
      ⨆ (ι : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin r) (s.w.adicCompletion E)) →ₗ[ℂ] ↥(OmSub om fV yv νV 𝓕V νW 𝓕W ψ ω))
        (_ : IsLinAt (omSub om fV yv νV 𝓕V νW 𝓕W ψ ω) s μ η ι), LinearMap.range ι := by sorry
