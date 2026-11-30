-- Prove2me | solution 1 for GlobalTheory.EdgeAlg.isInt_pow_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:29:58.893136+00:00
-- url     : https://prove2.me/submissions/b7c1c0fe-e092-4a5a-9fd8-176ae08f393b

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometric
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_EdgeAlg_isInt_natCast
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_06.hex_60.Thm_GlobalTheory_K5_TopGeo_isInt_natCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EdgeAlg
open GlobalTheory.K5.Basic
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.EdgeAlg
theorem _root_.solution (c : ℕ) : IsInt p ((p : Ω) ^ c) := by
  have := isInt_natCast (p := p) (Ω := Ω) (p ^ c)
  simpa using this
end GlobalTheory.EdgeAlg
