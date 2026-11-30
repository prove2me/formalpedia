-- Prove2me | Theorems.hex_12.hex_b0.Thm_GlobalTheory_TamCnt_congG_anti
-- name    : GlobalTheory.TamCnt.congG_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:09:30.648838+00:00
-- url     : https://prove2.me/theorems/12b0fff6-62b4-5daf-b582-1021cad2bb76
-- title:
--   Tam Cnt: cong G anti
-- statement:
--   The Tam Cnt construction uses the cong G anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemGenLatSmul.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemGenLatSmul.lean#L154-L156

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.TamCnt.congG_anti (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    congG σ J Λ v (k + 1) ≤ congG σ J Λ v k := by sorry
