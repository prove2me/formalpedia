-- Prove2me | Theorems.hex_1b.hex_ff.Thm_GlobalTheory_WeylMinorDual_weyl_dual_minors
-- name    : GlobalTheory.WeylMinorDual.weyl_dual_minors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:08.749293+00:00
-- url     : https://prove2.me/theorems/1bffc529-cd99-52a7-a044-95d820ff88c3
-- title:
--   Weyl Minor Dual: weyl dual minors
-- statement:
--   The Weyl Minor Dual construction uses the weyl dual minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L354-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L354-L447

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility

theorem GlobalTheory.WeylMinorDual.weyl_dual_minors : ∀ {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (ν : ι → YoungDiagram) (lam : ι → DomWeight n) (e : ι → ℕ), (∀ s (r : Fin n), ((ν s).rowLen r : ℤ) = (lam s).w r - (lam s).detShift + e s) → (∀ s, (ν s).colLen 0 ≤ n) → ∃ c : ℚ, 0 < c ∧ (∀ w : HeightOneSpectrum (𝓞 K), ∀ P ∈ Formalism.L2.DIV.VV K lam, P ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (delStd K lam) ↔ ∀ J : KM.ColChoice n ν, ((c : K)⁻¹ * fockB (P * ∏ τ, frDet K n τ ^ e τ) (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J))) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧ ∀ J : KM.ColChoice n ν, (∀ s (k : Fin ((ν s).rowLen 0)) (i : Fin ((ν s).colLen k)), (J s k i : ℕ) = i) → (c : K) = fockB (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J)) (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J)) := by sorry
