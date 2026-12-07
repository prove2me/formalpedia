-- Prove2me | Theorems.hex_01.hex_89.Thm_UpperTheory_KN_linearIndependent_Ql_integerBasis_smul_latticeBasis
-- name    : UpperTheory.KN.linearIndependent_Ql_integerBasis_smul_latticeBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:10.748483+00:00
-- url     : https://prove2.me/theorems/018958c9-5ac2-5bb7-a107-9967f17301c6
-- title:
--   KN: linear Independent Ql integer Basis smul lattice Basis
-- statement:
--   The KN construction uses the linear Independent Ql integer Basis smul lattice Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LinearIndependentQlIntegerBasisSmulLatticeBasis.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LinearIndependentQlIntegerBasisSmulLatticeBasis.lean#L41-L44

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_71.hex_37.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LinearIndependentQlIntegerBasisSmulLatticeBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.KN.linearIndependent_Ql_integerBasis_smul_latticeBasis :
    ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (κ σ : Type) [Fintype κ] [Fintype σ] (b : Module.Basis κ ↥(OL LL) ↥T.L.T) (ω : Module.Basis σ ℤ_[l] ↥(OL LL)), LinearIndependent ℚ_[l] (fun p : σ × κ => ((ω p.1 : ↥(OL LL)) : ↥LL.1) • ((b p.2 : ↥T.L.T) : T.V)) := by sorry
