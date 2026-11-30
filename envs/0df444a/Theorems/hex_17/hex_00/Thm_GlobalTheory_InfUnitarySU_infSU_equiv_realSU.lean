-- Prove2me | Theorems.hex_17.hex_00.Thm_GlobalTheory_InfUnitarySU_infSU_equiv_realSU
-- name    : GlobalTheory.InfUnitarySU.infSU_equiv_realSU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:39.015326+00:00
-- url     : https://prove2.me/theorems/17009d4b-d69d-575f-ac68-83af2560acc5
-- title:
--   Inf Unitary SU: inf SU equiv real SU
-- statement:
--   The Inf Unitary SU construction uses the inf SU equiv real SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L180-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L180-L192

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.InfUnitarySU

theorem GlobalTheory.InfUnitarySU.infSU_equiv_realSU : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)),
    (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
    ∀ Φ : (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E) ≃ₜ (Ψ → ℂ), (∀ z ρ, Φ z ρ = θ ρ z) →
    ∃ f : ((Matrix.GeneralLinearGroup.det.comp
        (HR (Ainf (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ).subtype).ker :
          Subgroup (HA (Ainf (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ)) ≃ₜ* realSU Ψ G,
      ∀ g ρ, ((f g : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
        ((HA.mat (Ainf (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ g.1 :
          GL (Fin r) (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
            Matrix (Fin r) (Fin r) (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)).map (θ ρ) := by sorry
