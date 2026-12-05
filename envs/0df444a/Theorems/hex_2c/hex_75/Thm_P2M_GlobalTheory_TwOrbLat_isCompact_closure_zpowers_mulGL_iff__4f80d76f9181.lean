-- Prove2me | Theorems.hex_2c.hex_75.Thm_P2M_GlobalTheory_TwOrbLat_isCompact_closure_zpowers_mulGL_iff__4f80d76f9181
-- name    : P2M_GlobalTheory_TwOrbLat_isCompact_closure_zpowers_mulGL_iff__4f80d76f9181
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:05:19.606432+00:00
-- url     : https://prove2.me/theorems/2c7596a5-b41a-5026-8741-4183ae85ff87
-- title:
--   P2 M Global Theory Tw Orb Lat is Compact closure zpowers mul GL iff  4f80d76f9181: P2 M Global Theory Tw Orb Lat is Compact closure zpowers mul GL iff  4f80d76f9181
-- statement:
--   The P2 M Global Theory Tw Orb Lat is Compact closure zpowers mul GL iff  4f80d76f9181 construction uses the P2 M Global Theory Tw Orb Lat is Compact closure zpowers mul GL iff  4f80d76f9181 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactClosureZpowersLeftMulGLIffIntegral.lean#L164-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactClosureZpowersLeftMulGLIffIntegral.lean#L164-L185

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_f9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersLeftMulGLIffIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {a : ℕ} {B : GlobalTheory.UnitLemma.InvAlg K} (b : Module.Basis (Fin a) K.E B.A)

theorem P2M_GlobalTheory_TwOrbLat_isCompact_closure_zpowers_mulGL_iff__4f80d76f9181 (he : ∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1)
    (t : B.Aˣ) : IsCompact (closure (Subgroup.zpowers (mulGL e b t) : Set (GLw a w))) ↔
      t ∈ GlobalTheory.UnitLemma.intUnits K.O B.A := by sorry

alias «GlobalTheory».«TwOrbLat».«isCompact_closure_zpowers_mulGL_iff'» := P2M_GlobalTheory_TwOrbLat_isCompact_closure_zpowers_mulGL_iff__4f80d76f9181
