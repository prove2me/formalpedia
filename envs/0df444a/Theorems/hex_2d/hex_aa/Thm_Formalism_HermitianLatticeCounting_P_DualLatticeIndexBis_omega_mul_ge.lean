-- Prove2me | Theorems.hex_2d.hex_aa.Thm_Formalism_HermitianLatticeCounting_P_DualLatticeIndexBis_omega_mul_ge
-- name    : Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis.omega_mul_ge
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:31:02.516281+00:00
-- url     : https://prove2.me/theorems/2daa9bb4-1fd5-4b81-984c-7f0b5ef828a5
-- title:
--   Dual Lattice Index Bis: omega mul ge
-- statement:
--   The Dual Lattice Index Bis construction uses the omega mul ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/ColonCountWeighted.lean#L227-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/ColonCountWeighted.lean#L227-L233

import Definitions.hex_3e.hex_3a.Def_Formalism_FlagUnipotentLattices_IdealCountLeW
import Definitions.hex_3d.hex_5d.Def_Formalism_HyperbolicPlaceProducts_SecondLevelArithmeticNorm
import Definitions.hex_a3.hex_fa.Def_Lemmata_GeneralBFactSecondMore_Imports
import Definitions.hex_f3.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ColonCountWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S6
open scoped BigOperators
open NumberField
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis

theorem Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis.omega_mul_ge {q n' : ℕ} (hq : 1 < q) (hn' : 1 ≤ n') :
    1 + (Nat.primeFactorsList n').length ≤ (Nat.primeFactorsList (q * n')).length := by sorry
