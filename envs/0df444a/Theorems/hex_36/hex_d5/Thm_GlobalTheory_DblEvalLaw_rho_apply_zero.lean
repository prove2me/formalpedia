-- Prove2me | Theorems.hex_36.hex_d5.Thm_GlobalTheory_DblEvalLaw_rho_apply_zero
-- name    : GlobalTheory.DblEvalLaw.rho_apply_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:16.088269+00:00
-- url     : https://prove2.me/theorems/36d5338b-0f5b-55ce-93dd-6ebbceca4fd5
-- title:
--   Dbl Eval Law: rho apply zero
-- statement:
--   The Dbl Eval Law construction uses the rho apply zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L162-L173

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DblEvalLaw
open Matrix
variable {R A : Type} [CommRing R] [Invertible (2 : R)] [CommRing A] [Algebra R A] {c : A →ₐ[R] A}
  {α β m' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype m'] [DecidableEq m']
  (e : m' ⊕ m' ≃ β)

theorem GlobalTheory.DblEvalLaw.rho_apply_zero {ψ : AddChar R ℂ} {ξ : A} {JA : Matrix α α A} {JB : Matrix β β A} {κ : Type}
    [Fintype κ] {d : Darboux (symp c ξ JA JB) κ} {dd : Darboux (symp c ξ JA (WeilM.dbl JB)) (κ ⊕ κ)}
    (hdd : IsDblCoord c ξ JA JB d dd) (hΔ : ∀ u : Matrix α β A, (∀ i, u i ∈ diagSub A e) → (d.e u).1 = 0)
    (z : Matrix α β A) (φ : (κ ⊕ κ → R) → ℂ) :
    dd.rho ψ (z * (fromRows (blkA₁ (A := A) e) (blkA₂ e))ᵀ) φ 0 = φ 0 := by sorry
