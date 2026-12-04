-- Prove2me | Theorems.hex_16.hex_a2.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_blkX
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blkX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:34.672129+00:00
-- url     : https://prove2.me/theorems/16a26b75-8fa7-5db2-a2ef-f0bc53c178b7
-- title:
--   Middle Frame Lemmas: blk X
-- statement:
--   The Middle Frame Lemmas construction uses the blk X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L372-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L372-L414

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_69.hex_b7.Thm_Formalism_L2_PairingIndexBounds_Ent_szT_le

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [CharZero Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blkX (hS : XShape) (j : ℕ) (b : BX X) (i0 : X.Pl → ℕ)
    (I : ∀ k : Fin (cX X j b), Fin (szT X j b k) → Fin (NJ X (j + 1))) (hI : ∀ k, Function.Injective (I k)) :
    ∃ (J : Fin (cX X j b) → ℕ → Fin (NJ X (j + 1))) (ε : Kc), (ε = 1 ∨ ε = -1) ∧
      ∀ (Γ Γi : Matrix (Fin (NJ X j)) (Fin (NJ X j)) Kc) (Γ' Γ'i : Matrix (Fin (NJ X (j + 1))) (Fin (NJ X (j + 1))) Kc),
        Γ * Γi = 1 → Γ' * Γ'i = 1 → ∀ (d0 : Matrix (Fin (NJ X j)) (Fin (NJ X (j + 1))) Kc) (y : Fin (NJ X j) → ℕ → Kc),
        fockR (tgtN X Kc j b (mulC ((if IsOddPos b.2 then Γi else Γ.transpose).transpose * d0 *
              (if IsOddPos b.2 then Γ'.transpose else Γ'i)).transpose (xT X j b Γ Γi y)))
            (rowAct Kc (Γ' * DgX X Kc j i0 b.1).transpose (bideterminant Kc (szT X j b) (szT_le X j b) I)) =
          ε * (if IsOddPos b.2 then (Γ' * DgX X Kc j i0 b.1).det ^ (cX X j b)
              else (p : Kc) ^ (-((∑ k : Fin (cX X j b), min (X.colHt b.1 (j + 1) b.2 k.val) (i0 b.1) : ℕ) : ℤ))) *
            cN Kc (nuT X j b) *
            ∏ k : Fin (cX X j b), ((p : Kc) ^ (if IsOddPos b.2 then
                ((Finset.range (X.colHt b.1 (j + 1) b.2 k.val)).filter fun i' => (J k i').val < i0 b.1).card
              else min (X.colHt b.1 (j + 1) b.2 k.val) (i0 b.1) -
                ((Finset.range (X.colHt b.1 (j + 1) b.2 k.val)).filter fun i' => (J k i').val < i0 b.1).card) *
              (Matrix.of fun i i' : Fin (X.colHt b.1 (j + 1) b.2 k.val) => mulC d0.transpose y (J k i'.val) i.val).det) := by sorry
