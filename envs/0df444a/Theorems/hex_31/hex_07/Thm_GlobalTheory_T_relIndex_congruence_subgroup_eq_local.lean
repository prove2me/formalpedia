-- Prove2me | Theorems.hex_31.hex_07.Thm_GlobalTheory_T_relIndex_congruence_subgroup_eq_local
-- name    : GlobalTheory.T.relIndex_congruence_subgroup_eq_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:02.041138+00:00
-- url     : https://prove2.me/theorems/3107e447-a199-5b27-9d7a-bdb26f84f8f1
-- title:
--   T: rel Index congruence subgroup eq local
-- statement:
--   The T construction uses the rel Index congruence subgroup eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCongruenceSubgroupEqLocalStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCongruenceSubgroupEqLocalStatement.lean#L11-L12

import Mathlib
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocal
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocalStatement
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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_congruence_subgroup_eq_local : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ), (GlobalTheory.TamCnt.congG σ J Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.congG σ J Λ v k) = (GlobalTheory.TamCnt.locCong σ J Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.locCong σ J Λ v k) := by sorry
