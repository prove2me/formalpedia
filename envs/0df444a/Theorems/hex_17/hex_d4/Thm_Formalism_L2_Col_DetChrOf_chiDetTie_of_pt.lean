-- Prove2me | Theorems.hex_17.hex_d4.Thm_Formalism_L2_Col_DetChrOf_chiDetTie_of_pt
-- name    : Formalism.L2.Col.DetChrOf.chiDetTie_of_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:57:22.886847+00:00
-- url     : https://prove2.me/theorems/17d4d100-c4a4-536b-a420-98d9db9eaf2e
-- title:
--   Det Chr Of: chi Det Tie of pt
-- statement:
--   The Det Chr Of construction uses the chi Det Tie of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrOfChi.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrOfChi.lean#L24-L37

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrOf
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)

theorem Formalism.L2.Col.DetChrOf.chiDetTie_of_pt (σ₀ : X.K →+* ℂ) (Dc : DetChr X R.m) (hc : Formalism.BasicNotions.CMData X.F X.E) (Am : Formalism.L2.Ker.Amb X)
    (u : Pr.Word) (f : ∀ a : ℕ, Submodule (𝓞 X.E) (Sp X.E a) → ℂ)
    (hF : ∀ a b N N', Am.chiF a b N N' = f a N ^ (((b / 2 : ℕ) : ℤ)) * f b N' ^ (-((a / 2 : ℕ) : ℤ)))
    (hpt : ∀ j (cl : StCl W Λ u j), σ₀ ((Formalism.L2.DIV.detTw hc.sig Dc.chi (repPt W Λ hc u j cl) : X.Kˣ) : X.K) =
      f (R.N j) (repN W Λ u j cl)) :
    ChiDetTie W Λ σ₀ Dc hc Am u := by sorry
