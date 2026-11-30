-- Prove2me | Theorems.hex_2a.hex_8b.Thm_Formalism_L2_NX_MtVReal_qprod_eq
-- name    : Formalism.L2.NX.MtVReal.qprod_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:36:35.236134+00:00
-- url     : https://prove2.me/theorems/2a8b4e74-988a-5310-ac0c-5f4a02974347
-- title:
--   Mt VReal: qprod eq
-- statement:
--   The Mt VReal construction uses the qprod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L372-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L372-L396

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
open Formalism.L2.NX

theorem Formalism.L2.NX.MtVReal.qprod_eq {D : D7} {i : D.ntw.Tw} {j : ℕ} {b : Bool} {k : ℕ} {Q : Finset (PlE D.host)}
    {ψ ψ' : G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ} {e : ℤ} {W₀ : Type} [AddCommGroup W₀]
    [Module (FractionRing (D.ntw.O i)) W₀] {ρ₀ : Representation (FractionRing (D.ntw.O i)) (GQ D.host.E D.R.nV) W₀}
    {τ : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), (ZMod (D.host.g kv.1))ˣ →* (FractionRing (D.ntw.O i))ˣ}
    (M : MtVReal D i j b k Q ψ e W₀ ρ₀ τ) (M' : MtVReal D i j b k Q ψ' e W₀ ρ₀ τ)
    (hJ : M.J = M'.J) (hχ : ∀ κ (h : κ ∈ M.J) (h' : κ ∈ M'.J), M.χ ⟨κ, h⟩ = M'.χ ⟨κ, h'⟩)
    (hQP : M'.QP = M.QP) (hDP : M'.DP = M.DP) (hsp : M'.sp = M.sp)
    (hg : ∀ κ, (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk),
        gVal D i k b kv (M.sp (pG D kv)) (M.redG kv) (τ kv) (locM (M.sp (pG D kv)) κ)) =
      ∏ kv : (Σ kk : Fin 2, D.nd.PlG kk),
        gVal D i k b kv (M'.sp (pG D kv)) (M'.redG kv) (τ kv) (locM (M'.sp (pG D kv)) κ))
    (κ : GAf D.host.E D.R.nV) (h : κ ∈ M.J) :
    (∏ P ∈ M.QP, ofOk D i k (tameVal ψ P e (resRep (M.sp P) P (detT D.R.r (locM (M.sp P) κ)))).1) =
      ∏ P ∈ M.QP, ofOk D i k (tameVal ψ' P e (resRep (M.sp P) P (detT D.R.r (locM (M.sp P) κ)))).1 := by sorry
