-- Prove2me | Theorems.hex_1b.hex_34.Thm_Spinor_positiveChiral_zero_eq_evenExteriorSubmodule
-- name    : Spinor.positiveChiral_zero_eq_evenExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:20:02.033577+00:00
-- url     : https://prove2.me/theorems/1b34f1a5-078e-5528-a92e-4a5e7fed21ec
-- title:
--   Spinor: positive Chiral zero eq even Exterior Submodule
-- statement:
--   On the zero-form chosen model `⋀W`, the transported positive-chiral submodule is the explicit
--   even-degree summand `⋀^even W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L288-L293
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L288-L293

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
variable [Invertible (2 : K)]
omit [FiniteDimensional K V]

theorem Spinor.positiveChiral_zero_eq_evenExteriorSubmodule :
    positiveChiral (R := K) (M := W) (0 : QuadraticForm K W) =
      evenExteriorSubmodule (K := K) W := by sorry
