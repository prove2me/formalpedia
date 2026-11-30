-- Prove2me | Theorems.hex_0d.hex_23.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tiedOp_inv
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:50:24.566311+00:00
-- url     : https://prove2.me/theorems/0d23b8b0-7000-5c3e-959e-0ee7a76b2cad
-- title:
--   Normal Form Relations: tied Op inv
-- statement:
--   The Normal Form Relations construction uses the tied Op inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L80-L85

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_inv {a b : Q.Pr V} {a' b' : MA.A P (MA.DQ P)} (h : IsIntertwinedEndomorphism τ a.1 a') (h1 : a * b = 1)
    (h2 : b' * a' = 1) : IsIntertwinedEndomorphism τ b.1 b' := by sorry
