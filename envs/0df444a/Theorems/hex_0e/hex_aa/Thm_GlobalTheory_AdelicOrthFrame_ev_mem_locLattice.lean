-- Prove2me | Theorems.hex_0e.hex_aa.Thm_GlobalTheory_AdelicOrthFrame_ev_mem_locLattice
-- name    : GlobalTheory.AdelicOrthFrame.ev_mem_locLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:23.953404+00:00
-- url     : https://prove2.me/theorems/0eaad663-f636-5d5e-9cae-093e944ce2a4
-- title:
--   Adelic Orth Frame: ev mem loc Lattice
-- statement:
--   The Adelic Orth Frame construction uses the ev mem loc Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L119-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L119-L133

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
variable {n : ℕ}

theorem GlobalTheory.AdelicOrthFrame.ev_mem_locLattice (v : HeightOneSpectrum (𝓞 𝔽)) {Λ : Submodule (𝓞 E) (Fin n → E)} {x : Fin n → 𝔸}
    (hx : x ∈ Formalism.L2.Herm.hatL (F := 𝔽) Λ) : (fun i => ev v (x i)) ∈ locLattice v Λ := by sorry
