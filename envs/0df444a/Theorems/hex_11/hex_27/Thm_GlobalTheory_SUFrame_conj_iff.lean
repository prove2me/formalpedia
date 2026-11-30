-- Prove2me | Theorems.hex_11.hex_27.Thm_GlobalTheory_SUFrame_conj_iff
-- name    : GlobalTheory.SUFrame.conj_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:28.987322+00:00
-- url     : https://prove2.me/theorems/1127f223-47d6-5cf7-86cd-c223eee0550d
-- title:
--   SUFrame: conj iff
-- statement:
--   The SUFrame construction uses the conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L131-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L131-L193

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrime
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff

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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUFrame.conj_iff (S : Subring A) (σ : A →+* A) (J : Matrix n n A) (ϖ : A) (k : ℕ) (P : GL n A)
    (L K : Set (n → A)) (hL : ∀ y, (∀ i, y i ∈ S) ↔ (P : Matrix n n A) *ᵥ y ∈ L)
    (hK : ∀ y, y ∈ K ↔ ∃ z ∈ L, y = ϖ ^ k • z) (g : GL n A) :
    (g ∈ Formalism.UG.UJ σ J ∧ (g : Matrix n n A).det = 1 ∧ (∀ y, y ∈ L ↔ (g : Matrix n n A) *ᵥ y ∈ L) ∧
      ∀ y ∈ L, ((g : Matrix n n A) - 1) *ᵥ y ∈ K) ↔
    g ∈ (congSU S σ (Formalism.UG.cT σ (P : Matrix n n A) * J * (P : Matrix n n A)) ϖ k).map
      (MulAut.conj P).toMonoidHom := by sorry
