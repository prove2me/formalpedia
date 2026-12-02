-- Prove2me | Theorems.hex_03.hex_6b.Thm_P2M_GlobalTheory_EtC_ConerveNerve_cmp___cb93c2c8505b
-- name    : P2M_GlobalTheory_EtC_ConerveNerve_cmp___cb93c2c8505b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:01.471619+00:00
-- url     : https://prove2.me/theorems/036b20b9-fa39-51de-b731-266826481ef7
-- title:
--   P2 M Global Theory Et C Conerve Nerve cmp   cb93c2c8505b: P2 M Global Theory Et C Conerve Nerve cmp   cb93c2c8505b
-- statement:
--   The P2 M Global Theory Et C Conerve Nerve cmp   cb93c2c8505b construction uses the P2 M Global Theory Et C Conerve Nerve cmp   cb93c2c8505b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushouts.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushouts.lean#L17-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveMapEqCechNerveOfPreservesWidePushouts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConerveNerve
variable {T : Type 1} [Category.{0} T] (Ψ : T ⥤ PShᵒᵖ) {U V : T} (g : U ⟶ V) (J : Type) [HasWidePushout U (fun _ : J => V) (fun _ => g)]

theorem P2M_GlobalTheory_EtC_ConerveNerve_cmp___cb93c2c8505b (i : J) : cmp Ψ g J ≫ WidePullback.π _ i = (Ψ.map (WidePushout.ι _ i)).unop := by sorry

alias «GlobalTheory».«EtC».«ConerveNerve».«cmp_π» := P2M_GlobalTheory_EtC_ConerveNerve_cmp___cb93c2c8505b
