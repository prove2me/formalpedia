-- Prove2me | Theorems.hex_09.hex_e8.Thm_Formalism_L2_PairingIndexBounds_Ent_twist_even
-- name    : Formalism.L2.PairingIndexBounds.Ent.twist_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:28:24.339306+00:00
-- url     : https://prove2.me/theorems/09e86d90-aba3-5a9e-9be6-442d29b404a6
-- title:
--   Ent: twist even
-- statement:
--   The Ent construction uses the twist even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L537-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L537-L543

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.twist_even (a b : Fin n) (hab : a ≠ b) (c e : ℕ) (h : Fin c → ℕ) (hh : ∀ k, h k ≤ n) :
    map (rowGen R (n := n) a b).toRingHom
        ((Matrix.of fun a i : Fin n => gX R n a i.val).det ^ e * hvE (gX R n) (gY R n) c h hh) =
      eval₂ ((C : Polynomial (MvPolynomial (Fin n × Fin n) R) →+* MvPolynomial (ℕ × Fin n) _).comp Polynomial.C)
        (fun v => map (Polynomial.mapRingHom (algebraMap R (MvPolynomial (Fin n × Fin n) R))) (psiE R a b v))
        ((Matrix.of fun a i : Fin n => gX R n a i.val).det ^ e * hvE (gX R n) (gY R n) c h hh) := by sorry
