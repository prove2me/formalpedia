-- Prove2me | Theorems.hex_3b.hex_dc.Thm_Formalism_L2_Col_vb_mem_locP_BvLat_iff
-- name    : Formalism.L2.Col.vb_mem_locP_BvLat_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:47.446588+00:00
-- url     : https://prove2.me/theorems/3bdc323a-0d01-5ecc-8114-4e46ec981eff
-- title:
--   Col: vb mem loc P Bv Lat iff
-- statement:
--   The Col construction uses the vb mem loc P Bv Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L67-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L67-L157

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ)
  (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K))
  (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
include hval hPr
open Classical

theorem Formalism.L2.Col.vb_mem_locP_BvLat_iff (u : Pr.Word) (j : ℕ) (lam' : X.Tau → DomWeight (R.N j))
    (hn : ∀ τ, (W.lamTrue u j τ).natW = (lam' τ).natW) (w : Pl.Pl) (hw : Pl.resChar w = Pr.T u) (hs : seenC Pr u (pw w))
    (v : {P // P ∈ Pr.vT u}) (d : ColDeco X Pr u (R.N j)) (F : VV X.K (W.lamTrue u j)) :
    haveI := hX.nonempty_Tau
    F ∈ localization₂ (pw w).asIdeal (BvLat W u j v d) ↔
      ∀ B B' : GL (Fin (R.N j)) X.E, IsLocBasis (Pr.T u) (d.1.Lsh : Set (Fin (R.N j) → X.E)) B →
        IsLocBasis (Pr.T u) ((d.1.L ⊔ v.1.asIdeal • d.1.Lsh : Submodule (𝓞 X.E) (Fin (R.N j) → X.E)) : Set (Fin (R.N j) → X.E)) B' →
        ∃ P ∈ vlIntSpan σ₀ Pl w lam', evV X.emb (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) σ₀ F =
          fnOf _ (shiftOf (W.lamTrue u j))
            (fun τ => @ite _ (τ = tauOfC (pw w) v.1) (Classical.propDecidable _)
              (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
              (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)) P := by sorry
