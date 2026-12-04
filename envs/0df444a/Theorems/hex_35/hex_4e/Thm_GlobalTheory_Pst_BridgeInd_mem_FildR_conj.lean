-- Prove2me | Theorems.hex_35.hex_4e.Thm_GlobalTheory_Pst_BridgeInd_mem_FildR_conj
-- name    : GlobalTheory.Pst.BridgeInd.mem_FildR_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:34:49.268055+00:00
-- url     : https://prove2.me/theorems/354e9d64-4142-501b-b220-39d84bb27933
-- title:
--   Bridge Ind: mem Fild R conj
-- statement:
--   The Bridge Ind construction uses the mem Fild R conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L277-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L277-L294

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {K K' : FinExt l} {g : GQ l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K') V}
  (hρ : ∀ (h : ↥(GK K)) (h' : ↥(GK K')), (h' : GQ l) = g * h * g⁻¹ → ρ' h' = ρ h)
  (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1)
include hρ hK

theorem GlobalTheory.Pst.BridgeInd.mem_FildR_conj (τ₁ : ↥K.1 →ₐ[ℚ_[l]] LL) (τ₂ : ↥K'.1 →ₐ[ℚ_[l]] LL)
    (hτ : ∀ (c : ↥K.1) (c' : ↥K'.1), (c' : Om l) = g c → τ₂ c' = τ₁ c) (a : ℤ) (x : V ⊗[ℚ_[l]] P.R.BdR) :
    x ∈ FildR (P.PD K) ρ τ₁ a ↔ conjdR P LL V g x ∈ FildR (P.PD K') ρ' τ₂ a := by sorry
