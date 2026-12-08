-- Prove2me | Theorems.hex_09.hex_8b.Thm_GlobalTheory_CuspQuot_hasCuspImage_of_disjoint
-- name    : GlobalTheory.CuspQuot.hasCuspImage_of_disjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:24.401331+00:00
-- url     : https://prove2.me/theorems/098bc1e3-2ee5-51fa-b01c-ee497e6096f9
-- title:
--   Cusp Quot: has Cusp Image of disjoint
-- statement:
--   The Cusp Quot construction uses the has Cusp Image of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L15-L29

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspQuot.hasCuspImage_of_disjoint (π : CuspSub E a) {N : Submodule ℂ (Sm E a)} (hN : IsStable N) (hd : Disjoint N π.V)
    {f ψ : Sm E a} (hψ : ψ ∈ π.V) (h0 : ψ ≠ 0) (hf : f - ψ ∈ N) : HasCuspImage f := by sorry
