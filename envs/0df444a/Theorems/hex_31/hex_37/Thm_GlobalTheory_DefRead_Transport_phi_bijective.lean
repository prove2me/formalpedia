-- Prove2me | Theorems.hex_31.hex_37.Thm_GlobalTheory_DefRead_Transport_phi_bijective
-- name    : GlobalTheory.DefRead.Transport.phi_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:16:32.921296+00:00
-- url     : https://prove2.me/theorems/313702ff-807a-5857-871e-ffa90ffd8010
-- title:
--   Transport: phi bijective
-- statement:
--   The Transport construction uses the phi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPermutedDirectSumComplexification.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPermutedDirectSumComplexification.lean#L47-L63

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPermutedDirectSumComplexification
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DefRead GlobalTheory.DefRead.Transport
variable {Ks LL WL C : Type} [Field Ks] [Field LL] [Algebra Ks LL] [AddCommGroup WL] [Module LL WL] [Module Ks WL]
    [IsScalarTower Ks LL WL] [AddCommGroup C] [Module Ks C] [Algebra Ks ℂ] [Algebra LL ℂ] [IsScalarTower Ks LL ℂ]

theorem GlobalTheory.DefRead.Transport.phi_bijective (WK : Submodule Ks WL) (n : ℕ) (b : Fin n → WL) (hliK : LinearIndependent Ks b)
    (hspK : Submodule.span Ks (Set.range b) = WK) (hliL : LinearIndependent LL b)
    (hspL : Submodule.span LL (Set.range b) = ⊤) (e : C ≃ₗ[Ks] WK) :
    Function.Bijective (phi (LL := LL) (WK.subtype ∘ₗ e.toLinearMap)) := by sorry
