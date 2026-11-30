-- Prove2me | Theorems.hex_28.hex_50.Thm_GlobalTheory_SUFrame_compK_iff
-- name    : GlobalTheory.SUFrame.compK_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:45.332998+00:00
-- url     : https://prove2.me/theorems/2850fac5-bfa2-5ee3-9758-2e01a9bf00aa
-- title:
--   SUFrame: comp K iff
-- statement:
--   The SUFrame construction uses the comp K iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L199-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L199-L204

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.SUFrame

theorem GlobalTheory.SUFrame.compK_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (Λ : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (π : 𝓞 F) (hπ : π ∈ v.asIdeal)
    (hπ2 : π ∉ v.asIdeal ^ 2) (k : ℕ) (y : Fin n → Fv F v ⊗[F] E) :
    y ∈ GlobalTheory.TamCnt.compK Λ v k ↔ ∃ z ∈ GlobalTheory.TamCnt.compLat v (Λ : Set (Fin n → E)),
      y = ((1 : Fv F v) ⊗ₜ[F] algebraMap F E (π : F)) ^ k • z := by sorry
