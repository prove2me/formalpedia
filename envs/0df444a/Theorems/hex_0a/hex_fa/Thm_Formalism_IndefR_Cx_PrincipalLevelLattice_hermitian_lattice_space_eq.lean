-- Prove2me | Theorems.hex_0a.hex_fa.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_hermitian_lattice_space_eq
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.hermitian_lattice_space_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:49.021514+00:00
-- url     : https://prove2.me/theorems/0afa321b-4b33-52a6-b48d-e31f0d472cdf
-- title:
--   Principal Level Lattice: hermitian lattice space eq
-- statement:
--   The Principal Level Lattice construction uses the hermitian lattice space eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L18-L18

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.hermitian_lattice_space_eq : (principalHermitianLattice X cr b).V = (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) := by sorry
