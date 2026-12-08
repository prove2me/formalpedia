-- Prove2me | Theorems.hex_28.hex_0d.Thm_Formalism_L2_Col_recPerC_lower_emb
-- name    : Formalism.L2.Col.recPerC_lower_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:42:44.618047+00:00
-- url     : https://prove2.me/theorems/280d9933-1c66-5d7d-ac67-856e0e4793da
-- title:
--   Col: rec Per C lower emb
-- statement:
--   The Col construction uses the rec Per C lower emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StabMapRLInjective.lean#L204-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StabMapRLInjective.lean#L204-L213

import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R) (bm : Λ.β R.m)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG')
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable {W Λ bm ΛM}

theorem Formalism.L2.Col.recPerC_lower_emb (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (G : ChainGlob W σ₀) (A : ChainArgC W Λ G u) (hM : (rowGSD W ΛM).Ok) (F : StClC W Λ u R.m → FrS X σ₀ (R.N R.m) → ℂ)
    (φ : (topGSD W (Λ.lev R.m bm) u).EqFun) (hF : resTop W Λ bm σ₀ u F = (topEv W (Λ.lev R.m bm) σ₀ hσ u).emb φ) (c : (ptGSD W ΛM).Cl) :
    (recPerC bm hSG hX σ₀ hσ u G A hM).lowerMap ((recPerC bm hSG hX σ₀ hσ u G A hM).evz F) c =
      (ptEv W ΛM σ₀ hσ).ev (brC W u ((φ : (topGSD W (Λ.lev R.m bm) u).D → (topGSD W (Λ.lev R.m bm) u).V)
        (tilR hSG u ((ptGSD W ΛM).outSec.rep c)))) := by sorry
