-- Prove2me | Theorems.hex_11.hex_33.Thm_UpperTheory_Cb_BimoduleProjections_exists_strictHenselian_absolutely_closed_local_ring
-- name    : UpperTheory.Cb.BimoduleProjections.exists_strictHenselian_absolutely_closed_local_ring
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:56.632249+00:00
-- url     : https://prove2.me/theorems/1133fe7f-b0cb-5201-9d35-d24072ad99f4
-- title:
--   Bimodule Projections: exists strict Henselian absolutely closed local ring
-- statement:
--   The Bimodule Projections construction uses the exists strict Henselian absolutely closed local ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L169-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L169-L207

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections

theorem UpperTheory.Cb.BimoduleProjections.exists_strictHenselian_absolutely_closed_local_ring {B : Scheme.{0}} [IsIntegral B] (v : B) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsLocalRing T) (τ : Sp T ⟶ B),
      AIC T ∧ SH T ∧ IsAlgClosed (FractionRing T) ∧ IsAlgClosed (IsLocalRing.ResidueField T) ∧
      τ (IsLocalRing.closedPoint T) = v ∧
      ∀ u : Sp (FractionRing T), (Spec.map (CommRingCat.ofHom (algebraMap T (FractionRing T))) ≫ τ) u = genericPoint B := by sorry
