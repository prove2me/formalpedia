-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.comm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:07.405127+00:00
-- url     : https://prove2.me/submissions/b0903ec0-227a-4a3b-a497-a77b3f3ac0fb

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_e8.hex_36.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_mul
import Theorems.hex_32.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_unique
import Theorems.hex_5e.hex_22.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_mul
import Theorems.hex_a1.hex_64.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_S_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution {B B' : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) (hB' : B' ∈ Acl K) : B * B' = B' * B := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨s', hs'⟩ := hB'
  have e : (fun k => K.P * K.ρ (s k) * (K.P * K.ρ (s' k))) =
      fun k => K.P * K.ρ (s' k) * (K.P * K.ρ (s k)) := by
    funext k
    rw [S_mul, S_mul, mul_comm (s k)]
  have h1 : MT V (fun k => K.P * K.ρ (s k) * (K.P * K.ρ (s' k))) (B * B') := hs.mul hs'
  rw [e] at h1
  exact h1.unique (hs'.mul hs)
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
