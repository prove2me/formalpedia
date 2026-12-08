-- Prove2me | Theorems.hex_22.hex_99.Thm_Formalism_L2_Col_recChainC_Kmap
-- name    : Formalism.L2.Col.recChainC_Kmap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:06:55.540744+00:00
-- url     : https://prove2.me/theorems/2299096e-8015-5fc6-a359-65486c3267e9
-- title:
--   Col: rec Chain C Kmap
-- statement:
--   The Col construction uses the rec Chain C Kmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L161-L174

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)
variable {W Λ}

theorem Formalism.L2.Col.recChainC_Kmap (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArgC W Λ G u) (i : ℕ)
    (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) (x : VV X.K (W.lamTrue u i)) :
    (recChainC hX σ₀ G u A).Kmap i c c' (evV X.emb 1 (W.lamTrue u i) σ₀ x) =
      evV X.emb 1 (W.lamTrue u (i + 1)) σ₀ ((A.kk i c.1 c'.1).k (repC c) (repC c') x) := by sorry
