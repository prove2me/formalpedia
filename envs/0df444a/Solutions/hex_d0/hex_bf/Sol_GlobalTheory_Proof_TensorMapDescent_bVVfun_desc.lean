-- Prove2me | solution 1 for GlobalTheory.Proof.TensorMapDescent.bVVfun_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:52:01.726495+00:00
-- url     : https://prove2.me/submissions/87584d46-c0b8-4ff5-b04d-e38076c6ad18

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_58.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OnePlaceBranchStatement
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Theorems.hex_a4.hex_22.Thm_GlobalTheory_Proof_TensorMapDescent_map_ten
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_Proof_TensorMapDescent_ten_mem
import Theorems.hex_f5.hex_69.Thm_GlobalTheory_Proof_TensorMapDescent_ssB_desc
import Theorems.hex_aa.hex_69.Thm_Formalism_L2_Col_map_ten


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TensorMapDescent
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
namespace GlobalTheory.Proof.TensorMapDescent
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (i : VVIdx lam) :
    ∃ F ∈ VV K lam, bVVfun K' lam i = map φ F := by
  choose f hf hf' using fun τ => ssB_desc φ (lam τ).natW (i τ)
  refine ⟨ten f, ten_mem lam f hf, ?_⟩
  rw [map_ten]
  exact congrArg ten (funext hf')
end GlobalTheory.Proof.TensorMapDescent
