-- Prove2me | Theorems.hex_12.hex_61.Thm_Formalism_L2_KerInert_tie_host
-- name    : Formalism.L2.KerInert.tie_host
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:56:48.272782+00:00
-- url     : https://prove2.me/theorems/12611308-9a1e-50a4-ab91-34d0ee56e162
-- title:
--   Ker Inert: tie host
-- statement:
--   The Ker Inert construction uses the tie host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L290-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L290-L313

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.FrobeniusOrbits
open Formalism.L2.Th1.H (cmL CmOK)
variable {R : Ranks}

theorem Formalism.L2.KerInert.tie_host (H : Host R) (cc : Ideal (𝓞 H.K)) (δ : ℂ) (hcc : cc ≠ ⊥) (hodd : Odd (Ideal.absNorm cc)) (hδ : δ ≠ 0) :
    ∃ (a₀ g : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < H.d) (hl : (g : ℂ) * δ ≠ 0),
      CmOK a₀ b₀ c₀ H.d ∧ Ideal.absNorm cc = g ^ 2 * a₀ ∧ cc ≤ Ideal.span {(g : 𝓞 H.K)} ∧
      AddSubgroup.closure {w | ∃ c ∈ cc, w = δ * H.φ₀ (((c : H.K) : H.E))} =
        (cmL a₀ b₀ H.d ha hd ((g : ℂ) * δ) hl).lattice.toAddSubgroup := by sorry
