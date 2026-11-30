-- Prove2me | Theorems.hex_3c.hex_ba.Thm_GlobalTheory_FrameDual_part1
-- name    : GlobalTheory.FrameDual.part1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:11.363577+00:00
-- url     : https://prove2.me/theorems/3cba9843-e818-51e7-a055-0af759333940
-- title:
--   Frame Dual: part1
-- statement:
--   The Frame Dual construction uses the part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L78-L96

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1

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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.FrameDual.part1 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)} (hΛ : SelfDualLat G Λ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (P : Matrix (Fin r) (Fin r) E)
    (h1 : ∀ j, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧
      (algebraMap (maximalRealSubfield E) E s • fun i => P i j) ∈ Λ) (i j : Fin r) :
    ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s *
      (Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) P * Gᵀ * P) i j) := by sorry
