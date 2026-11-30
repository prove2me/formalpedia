-- Prove2me | Theorems.hex_13.hex_15.Thm_GlobalTheory_NabScale_polyAction_scaled_mem_locP_nabStd
-- name    : GlobalTheory.NabScale.polyAction_scaled_mem_locP_nabStd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:21.883138+00:00
-- url     : https://prove2.me/theorems/13158495-eda6-5c42-90a2-e903afc31947
-- title:
--   Nab Scale: poly Action scaled mem loc P nab Std
-- statement:
--   The Nab Scale construction uses the poly Action scaled mem loc P nab Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualWeylLatticeExistsNatPowSmulMem.lean#L72-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualWeylLatticeExistsNatPowSmulMem.lean#L72-L102

import Mathlib
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_c7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.NabScale
open MvPolynomial IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.NabScale.polyAction_scaled_mem_locP_nabStd {ι : Type} [Fintype ι] (lam : ι → DomWeight n)
    (w : HeightOneSpectrum (𝓞 K)) (g : ι → GL (Fin n) K) (c : K)
    (hc : ∀ τ, IntAt w (c • ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)))
    (hc' : ∀ τ, IntAt w (c • (((g τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) :
    ∀ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam),
      c ^ scaleExp lam • actP lam g F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam) := by sorry
