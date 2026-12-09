-- Prove2me | Theorems.hex_3f.hex_49.Thm_Formalism_L2_Col_vn_norm_round
-- name    : Formalism.L2.Col.vn_norm_round
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:44:25.587795+00:00
-- url     : https://prove2.me/theorems/3f49b252-554b-53fb-9886-015b1ca87c44
-- title:
--   Col: vn norm round
-- statement:
--   The Col construction uses the vn norm round property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L88-L112

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.vn_norm_round (h : (formGSD (roundPk X lam L) Λ).Ok) (R : (formGSD (roundPk X lam L) Λ).Rat) (s : X.K →+* ℂ)
    (o : Frames (gramC (1 : Matrix (Fin n) (Fin n) X.E) (embAt s X.emb))) (ho : o.IsON)
    (φ : (formGSD (roundPk X lam L) Λ).EqFun) :
    (majAt ((formGSD (roundPk X lam L) Λ).hB h) (stdFrame ((formGSD (roundPk X lam L) Λ).hGram h)) (InfinitePlace.mk s) φ φ).re =
      (letI := h.fintypeCl
       ∑ c : (formGSD (roundPk X lam L) Λ).Cl,
        (((Nat.card (MulAction.stabilizer (formGSD (roundPk X lam L) Λ).G ((formGSD (roundPk X lam L) Λ).outSec.rep c)) : ℕ) : ℂ)⁻¹).re *
          (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ)) *
          (nfAll lam
            (subP o.1 (MvPolynomial.map s
              (φ.1 ((formGSD (roundPk X lam L) Λ).outSec.rep c) : VV X.K lam).1))
            (subP o.1 (MvPolynomial.map s
              (φ.1 ((formGSD (roundPk X lam L) Λ).outSec.rep c) : VV X.K lam).1))).re) := by sorry
