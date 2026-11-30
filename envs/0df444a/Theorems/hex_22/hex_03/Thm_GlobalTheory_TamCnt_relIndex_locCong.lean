-- Prove2me | Theorems.hex_22.hex_03.Thm_GlobalTheory_TamCnt_relIndex_locCong
-- name    : GlobalTheory.TamCnt.relIndex_locCong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:02:15.474032+00:00
-- url     : https://prove2.me/theorems/220340ca-d9cd-526b-a23c-a49a5d1179cf
-- title:
--   Tam Cnt: rel Index loc Cong
-- statement:
--   The Tam Cnt construction uses the rel Index loc Cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexLocalCongruenceEqAbsNormPow.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexLocalCongruenceEqAbsNormPow.lean#L59-L68

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_d5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditiveStatement
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIffStatement
import Definitions.hex_9a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTraceStatement
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkewStatement
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEqStatement
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizerStatement
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrimeStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt

theorem GlobalTheory.TamCnt.relIndex_locCong : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (k : ℕ), 1 ≤ k → (GlobalTheory.TamCnt.locCong (IsCMField.complexConj E).toAlgHom Gᵀ Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.locCong (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k) = Ideal.absNorm v.asIdeal ^ (r ^ 2 - 1) := by sorry
