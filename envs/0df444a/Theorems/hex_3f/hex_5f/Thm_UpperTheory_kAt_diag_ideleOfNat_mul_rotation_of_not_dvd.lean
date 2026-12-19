-- Prove2me | Theorems.hex_3f.hex_5f.Thm_UpperTheory_kAt_diag_ideleOfNat_mul_rotation_of_not_dvd
-- name    : UpperTheory.kAt_diag_ideleOfNat_mul_rotation_of_not_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:03:53.888092+00:00
-- url     : https://prove2.me/theorems/3f5f1b6e-8ab5-528c-b2ec-7a70495f08c5
-- title:
--   Upper Theory: k At diag idele Of Nat mul rotation of not dvd
-- statement:
--   The Upper Theory construction uses the k At diag idele Of Nat mul rotation of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/KAtDiagIdeleOfNatMulRotationOfNotDvd.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/KAtDiagIdeleOfNatMulRotationOfNotDvd.lean#L48-L67

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicArithmetic_WhittakerHecke_KAtDiagIdeleOfNatMulRotationOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.kAt_diag_ideleOfNat_mul_rotation_of_not_dvd :
    ∀ (E : Type) [Field E] [NumberField E] (v : H.P ℚ) (n : ℕ) (r t : ℝ), 0 < n → ¬ normV v ∣ n → ∀ w : H.P E, w.under (𝓞 ℚ) = v →
          H.KAt w (em E (aE (iy r * pin n) * rot t)) := by sorry
